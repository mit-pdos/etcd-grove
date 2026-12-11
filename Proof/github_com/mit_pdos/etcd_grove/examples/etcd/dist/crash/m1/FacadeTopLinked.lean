/- Lean-first (no Rocq counterpart).

**Milestone 1, the boot-only theorem over the facade's realization** (etcd-grove-d4 hSC, group "facade", 2026-12-11;
K3 integration). The realization per member: `ImgR.ofParts (m1Parts c d bl i) c d bl i` (`m1/FacadeInst.lean`'s
`memberParts` at an image predicate `img` (the network's, `memberNet … |>.N.img`, which law (4)'s `dataNamesOk`
fixes; `M1Open` lets its prover choose it), the backend parameters at the member's cluster and `NewServer`'s
write-back budget `2 ^ 48 - 1`, `bootstrap.go:302-345`; the image-side families `False`, which `ImgR.bootOnly`
replaces). `imgOpen_of_m1` builds `Skel.ImgOpenLaws` from `M1Open`, the hypotheses still owed:
* `ns`: law (4) `newServer` (G2's `newServer_law_bootOnly_linked`, pending);
* `rt`: `BootRest.restTransfer` (rows C8/D8: the closed WAL and data files across a crash at rest);
* `alloc`: `FreshSpecs.alloc` (the stores' allocation, C1/D1: `walU_alloc`, `dataAllocU`);
Discharged here: `preT` (`m1_preT`), the first files and data representation (`m1_files`), `crashU`/`crashR`/`crashRS` (`facadeI_*`), the maps' laws (`skelK_ifFirst`, `skelK_IF_crashU/R`),
`preRT` (`PreR := True`). `etcd_bootonly_robust_m1 : M1Open → etcd_bootonly_robust.spec`.

Linking tier (applies `etcd_bootonly_robust_img`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeInst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MapsLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootOnlyImgLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section top

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

/-- The image-side families at the boot-only realization (`ImgR.bootOnly` replaces them, or nothing reads them at
`.fresh`): `False`. -/
def m1Extra : MemberExtra etcdDistGF where
  ProtoI := fun _ _ => iprop(False)
  ProtoX := fun _ _ => iprop(False)
  RecRel := fun _ _ => False
  CodeW := fun _ _ => iprop(False)
  CodeD := fun _ _ => iprop(False)
  CodeR := fun _ _ => iprop(False)
  CodeWF := fun _ _ _ => iprop(False)
  CodeDF := fun _ _ _ => iprop(False)

/-- **Member `i`'s parts** (see the module's docstring). -/
def m1Parts (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : w64 → backend.Data → IProp etcdDistGF) : ImgR.Parts etcdDistGF :=
  memberParts c d bl i img ⟨(memberClD c d bl).γ.cl, 2 ^ 48 - 1⟩ 0 m1Extra

/-- **What milestone 1 still owes for member `i`** (see the module's docstring), at the realization over
`m1Parts c d bl i img`. -/
structure M1Hyps [π : NetProtoGS] (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : w64 → backend.Data → IProp etcdDistGF) : Prop where
  ns : Robust.MemberDiskI.newServer.law (ImgR.IB (ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i))) c d bl i
  rt : ∀ (L0 L L' : GooseLocalGS etcdDistGF) (Qc : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w dd,
      Perennial.EtcdGrove.Skel.Model.hist ((ImgR.ofParts (m1Parts c d bl i img) c d bl i).K.αw w) = [] →
      letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
      ⊢ (ImgR.ofParts (m1Parts c d bl i img) c d bl i).RestW L0 w -∗ (ImgR.ofParts (m1Parts c d bl i img) c d bl i).RestD L0 dd -∗
        Fs.crashRest Qc (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
        (ImgR.ofParts (m1Parts c d bl i img) c d bl i).RestW L' w ∗ (ImgR.ofParts (m1Parts c d bl i img) c d bl i).RestD L' dd
  alloc : ∀ (L : GooseLocalGS etcdDistGF) (w : Robust.WalAbs) (dd : DA) (E : CoPset), (↑Fs.osShN : CoPset) ⊆ E →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
      (⊢ (ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i)).RestW L w -∗ (ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i)).RestD L dd ={E}=∗
        ∃ γw γd : GName, walAbsU γw (1 : Qp).half w ∗ ((ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i)).FW L).walProbeU γw ∗ ((ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i)).FW L).walInvU γw ∗
          dataAbsU γd (1 : Qp).half dd ∗ ((ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i)).FD L).isDataStoreU γd ∗ ((ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i)).FD L).dataInvU γd ∗
          (ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i)).PreW L γw ∗ (ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i)).PreD L γd ∗ (ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i)).U L γw)

/-- **`FreshSpecs.preT`** (C13; I-W, I-B): the stores' crash tokens are tokens, timeless (`WalU.preW_timeless`,
`PreDU_timeless`). -/
theorem m1_preT (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : w64 → backend.Data → IProp etcdDistGF) :
    ∀ L γw γd, Timeless ((ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i)).PreW L γw) ∧ Timeless ((ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i)).PreD L γd) := by
  intro L γw γd
  dsimp only [ImgR.bootOnly, ImgR.ofParts, m1Parts, memberParts, WalU.PreW]
  exact ⟨inferInstance, inferInstance⟩

/-- **The machine's first files and the data's first representation** (F3's hand-off; I-W, I-B, I-F;
`bootstrap.go:63-70`): `facade_files_split` (the WAL at rest at `none`, the empty data directory's part `RD0U`) and
`restFirstU` (the data directory's first at-rest representation, at the member's snapshot location's map). -/
theorem m1_files (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : w64 → backend.Data → IProp etcdDistGF) (Hd : d.WellFormed) (Hrb : receiptBound etcdDistGF ≤ etcdSteps) :
    facade_files.law (Q := m1Parts c d bl i img) (d := d) (i := i) (RD0U (memberDataNU c d bl i)) ∧
      facade_restFirst.law (ImgR.bootOnly (ImgR.ofParts (m1Parts c d bl i img) c d bl i)) c d bl i (RD0U (memberDataNU c d bl i)) := by
  refine ⟨?_, ?_⟩
  · intro L m σ hL hm Hσ
    exact facade_files_split d i Hd Hrb (memberDataNU c d bl i) rfl (memberWalLoc (memberNameD d i)) ⟨rfl, rfl⟩
      L m σ hL hm Hσ
  · intro L
    iintro H0 Ht ⟨%γsd, %hγ, Ha⟩
    have e : (memberDataNU c d bl i).γsd = γsd := by
      simp only [memberDataNU, hγ, Option.getD_some]
    irevert Ha
    rw [← e]
    iintro Ha
    dsimp only [ImgR.bootOnly, ImgR.ofParts, m1Parts, memberParts]
    have hR : RestDU (G := G) (memberDataNU c d bl i) img (atCtx L) DA.fresh =
        RestDU (G := G) (memberDataNU c d bl i) img L DA.fresh := rfl
    rw [hR]
    iapply restFirstU (memberDataNU c d bl i) img L $$ H0 [Ht] Ha
    dsimp only [memberDataNU]
    iexact Ht

/-- **`ImgR.BootHyps` from what milestone 1 still owes** (`facade_bootHyps` over `facade_freshSpecs`, with the crash
laws `facadeI_crashU/R/RS`, the maps' laws and `PreR`'s timelessness discharged). -/
theorem m1_bootHyps [π : NetProtoGS] (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : w64 → backend.Data → IProp etcdDistGF) (Hd : d.WellFormed) (Hauth : d.cfg.auth = false)
    (Hrb : receiptBound etcdDistGF ≤ etcdSteps) (h : M1Hyps c d bl i img) : ImgR.BootHyps (ImgR.ofParts (m1Parts c d bl i img) c d bl i) c d bl i := by
  obtain ⟨hf, hr⟩ := m1_files c d bl i img Hd Hrb
  refine facade_bootHyps (m1Parts c d bl i img) c d bl i h.rt ?_ h.ns
  exact facade_freshSpecs (m1Parts c d bl i img) c d bl i Hd Hauth (RD0U (memberDataNU c d bl i)) hf hr
    (skelK_ifFirst _) h.alloc (m1_preT c d bl i img)
    (facadeI_crashU c d bl i img _ 0 m1Extra) (facadeI_crashR c d bl i img _ 0 m1Extra)
    (skelK_IF_crashU _) (skelK_IF_crashR _)
    (fun L γs => by dsimp only [ImgR.bootOnly, ImgR.ofParts, m1Parts, memberParts]; infer_instance)
    (facadeI_crashRS c d bl i img _ 0 m1Extra)

end top

section m1open

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **What milestone 1 still owes, at every member** (`ImgOpenLaws`' binders and premises; see the module's
docstring): some image predicate `img` at which, given the start's names, `M1Hyps` holds. -/
def M1Open : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (boot : List LogEntry),
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (c : ClusterNames) (i : Nat),
      d.WellFormed → (d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0) →
      receiptBound etcdDistGF ≤ etcdSteps → EtcdEnv d → crypto.fips140.GodebugFips140Off →
      ∃ img : w64 → backend.Data → IProp etcdDistGF, Robust.MemberDiskI.StartOk c d boot → M1Hyps c d boot i img

theorem imgOpen_of_m1 (h : M1Open) : ImgOpenLaws := by
  intro _ _ _ _ _ _ _ _ _ d boot G π c i Hd Hcls Hrb Henv Hfips
  obtain ⟨img, himg⟩ := h d boot c i Hd Hcls Hrb Henv Hfips
  exact ⟨ImgR.ofParts (m1Parts c d boot i img) c d boot i, fun hSO => m1_bootHyps c d boot i img Hd Hcls.1 Hrb (himg hSO)⟩

end m1open

/-- **The boot-only robustness theorem, from what milestone 1 still owes** (`M1Open`). -/
theorem etcd_bootonly_robust_m1 (h : M1Open) : etcd_bootonly_robust.spec :=
  etcd_bootonly_robust_img (imgOpen_of_m1 h)

#print axioms etcd_bootonly_robust_m1

end Skel
end etcd_dist
end EtcdGrove
end Perennial
