/- Lean-first (no Rocq counterpart).

**Milestone 1, `FreshSpecs.alloc` at the facade's realization** (etcd-grove-d4 hSC, group "facade", 2026-12-11; rows
C1/D1). The stores' allocation at member `i`'s boot-only realization (`m1/FacadeInst.lean`'s `memberParts`): the WAL's
`walU_alloc` at the member's WAL location (I-W, `wal.go:94-287`: the WAL directory at rest, not yet created) and the
data store's `dataAllocU` at the member's data names (I-B, `bootstrap.go:63-70`, `fileutil.go:80-84`).

`dataAllocU`'s path premises are facts of the member's data directory `memberDataDir n` (`config.go:300-352` with the
examples' `DataBase`, `examples/lib/etcdstart`), derived from `d.WellFormed` (the deployment's names: `nameOk`, no `/`,
no NUL; at most `maxNameLen = 200` bytes, `DeploymentDefs.lean:212,247,264`); a member index outside the deployment
names `""`, which has the same facts. So they are no premise of the result.

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeInst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUAlloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WalAreas
public import Proof.go_etcd_io.etcd.server.v3.storage.WalLayoutFits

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

/-! ## The member's data directory -/

/-- A well-formed deployment's member name at any index (`""` outside the deployment) has no `/`, no NUL, and at most
200 bytes (`Deployment.WellFormed`'s `nameOk` and `maxNameLen`; I-B, the member's one data directory,
`config.go:300-352`). -/
theorem memberNameD_ok (d : Deployment) (i : Nat) (Hd : d.WellFormed) :
    slashB ∉ memberNameD d i ∧ nulB ∉ memberNameD d i ∧ (memberNameD d i).length ≤ 200 := by
  obtain ⟨-, -, hok, -, hlen⟩ := Hd.members
  unfold memberNameD
  rw [List.getD_eq_getElem?_getD]
  cases hm : d.members[i]? with
  | none => simp
  | some m =>
    simp only [Option.getD_some]
    have h := hok m (List.mem_of_getElem? hm)
    have hl := hlen m (List.mem_of_getElem? hm)
    unfold typed.maxNameLen at hl
    unfold typed.nameOk at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      decide_eq_true_eq] at h
    refine ⟨fun hs => ?_, fun hs => ?_, hl⟩
    · have := h.2 _ hs; simp [slashB] at this
    · have := h.2 _ hs; simp [nulB] at this

/-- `memberDataDir n` is the root form `/tmp/etcd-grove-data/<n>.etcd` when `n` has no `/` and no NUL. -/
theorem rootForm_memberDataDirB {n : GoString} (hs : slashB ∉ n) (hn : nulB ∉ n) :
    Fs.RootForm (memberDataDir n) := by
  refine ⟨[go!"tmp", go!"etcd-grove-data", n ++ go!".etcd"], by simp, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · decide
    · decide
    · refine ⟨by simp, ?_, ?_, ?_, ?_⟩
      · intro he; have := congrArg List.length he; simp at this
      · intro he; have := congrArg List.length he; simp at this
      · simp only [List.mem_append, not_or]; exact ⟨hs, by simp [slashB]⟩
      · simp only [List.mem_append, not_or]; exact ⟨hn, by simp [nulB]⟩
  · simp [memberDataDir, joinPath, slashB]

/-- **`dataAllocU`'s path premises at member `i`'s data names** (see the module's docstring). -/
theorem memberDataNU_paths [GooseExts] (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (Hd : d.WellFormed) :
    ((memberDataNU c d bl i).dd ≠ (memberDataNU c d bl i).rw ∧ cleanAbsPath (memberDataNU c d bl i).dd ∧
      (memberDataNU c d bl i).dd.length < 4096) ∧ Fs.DirFits (memberDataNU c d bl i).dd := by
  obtain ⟨hs, hn, hl⟩ := memberNameD_ok d i Hd
  simp only [memberDataNU]
  refine ⟨⟨?_, cleanAbsPath_of_rootForm (rootForm_memberDataDirB hs hn), ?_⟩, dirFits_memberDataDir _ hl⟩
  · intro h
    rw [walAreaOf_memberDataDir] at h
    unfold memberDataDir at h
    have := congrArg (List.take 17) h
    simp [List.append_assoc] at this
  · simp only [memberDataDir, List.length_append]
    have h1 : (go!"/tmp/etcd-grove-data/" : GoString).length = 21 := by decide
    have h2 : (go!".etcd" : GoString).length = 5 := by decide
    omega

/-! ## `FreshSpecs.alloc` -/


section alloc

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]

/-- **`FreshSpecs.alloc`** (C1/D1; I-W, I-B) at the boot-only realization of member `i`'s parts: `walU_alloc` at
`memberWalLoc` (the history-free side of `bootOnly`'s `RestW` dropped) and `dataAllocU` at `memberDataNU`, its path
premises from `d.WellFormed` (`memberDataNU_paths`). -/
theorem facadeI_alloc (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF) (p : BackendPU etcdDistGF) (lim : w64) (X : MemberExtra etcdDistGF)
    (Hd : d.WellFormed) :
    ∀ (L : GooseLocalGS etcdDistGF) (w : Robust.WalAbs) (dd : DA) (E : CoPset), (↑Fs.osShN : CoPset) ⊆ E →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
      (⊢ (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).RestW L w -∗
        (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).RestD L w dd ={E}=∗
        ∃ γw γd : GName, walAbsU γw (1 : Qp).half w ∗
          ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FW L).walProbeU γw ∗
          ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FW L).walInvU γw ∗
          dataAbsU γd (1 : Qp).half dd ∗
          ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FD L).isDataStoreU γd ∗
          ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FD L).dataInvU γd ∗
          (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).PreW L γw ∗
          (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).PreD L γd ∗
          (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).U L γw ∗ ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FD L).preFinU γd) := by
  intro L w dd E hE
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  obtain ⟨hc, hdf⟩ := memberDataNU_paths c d bl i Hd
  simp only [ImgR.bootOnly, ImgR.ofParts, memberParts, WalU.FW, WalU.PreW, WalU.RestW]
  iintro ⟨%hh, Hw⟩ Hd
  have hu : w = .none ∨ ∃ md m, w = .made md [] m := Perennial.EtcdGrove.etcd_dist.Skel.walOf_hist_nil.1 hh
  imod WalU.walU_alloc (memberWalLoc (memberNameD d i)) w E hu $$ Hw with ⟨%γw, Hwa, Hpr, Hwi, Hpw, HU⟩
  imod dataAllocU (memberDataNU c d bl i) img p lim L dd E hE etcd_theFs hc hdf $$ Hd with ⟨%γd, Hda, Hs, Hdi, Hpd, Hpf⟩
  imodintro
  iexists γw, γd
  iframe Hwa Hpr Hwi Hda Hs Hdi Hpw Hpd Hpf
  iunfold WalU.walUnlentU at HU
  iunfold WalU.walUnlentU
  iexact HU

end alloc

end Skel
end etcd_dist
end EtcdGrove
end Perennial
