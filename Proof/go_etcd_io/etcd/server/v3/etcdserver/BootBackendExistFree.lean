/-
**`bootstrapBackend.existFree.law` from `fileutil.Exist.spec`** (#85, 2026-12-04; the law,
`BootBackendLaws.lean`). `backend.fileFree p` is `fileFreeF p` at the program's file-extension
instances (`backend.onFs`, `False` with none); at those instances, `os.Stat` of the free name fails
(`os.Stat.wp_proofAbsentS`: the whole claim on the name, naming nothing), so `Exist` answers `false`
(`Exist.spec`), the claim given back. A law over `Exist.spec` at every instance, as
`bootFs.touchData_law_holds` (`BootFsLaws.lean`) over `TouchDirAll.spec` (`.dir`): the server's Link has no
proof of `Exist` (proved in the WAL Link, at the file extension's instances). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Proof.os.StatS

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapBackend.existFree.law`** from `fileutil.Exist.spec` at every file-extension instance
(see the file header). -/
theorem bootstrapBackend.existFree_law_holds
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.existFree.law (GF := GF) (hG := hG) := by
  intro p
  iintro %Φ ⟨#Hpkg, Hf⟩ HΦ
  unfold backend.fileFree
  cases hc : backend.theFs GF with
  | none =>
    rw [backend.onFs_none hc]
    icases Hf with %Hf
    exact Hf.elim
  | some c =>
    rw [backend.onFs_some hc]
    letI := c.S; letI := c.ok; letI := c.has
    have hStat : {{ (backend.fileFreeF p : IProp GF) }} (App (Val (@! os.Stat)) (Val #p))
        {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err);
          ⌜err ≠ interface.nil⌝ ∗ backend.fileFreeF p }} := by
      iintro %Ψ Hf HΨ
      iunfold backend.fileFreeF at Hf
      icases Hf with ⟨%R, %d, %b, %dq, %j, %qc, %h, %hp, #Hos, #Hsh, Hp, Hperm, Hn⟩
      obtain ⟨hpath, hnm, hcur, hfits⟩ := hp
      subst hpath
      wp_apply os.Stat.wp_proofAbsentS d b R j (.only [b]) dq (DFrac.own 1) h qc hnm
          (by simp [Fs.NameSet.Mem]) hcur $$ [Hp Hn Hperm]
        as %fi %err ⟨Hp, Hn, Hperm, %herr⟩
      · iframe; iframe #
      iapply HΨ
      isplitr
      · ipureintro; exact herr
      iunfold backend.fileFreeF
      iexists R, d, b, dq, j, qc, h
      iframe
      iframe #
      ipureintro; exact ⟨rfl, hnm, hcur, hfits⟩
    wp_apply hE p _ (fun err => iprop(⌜err ≠ interface.nil⌝ ∗ backend.fileFreeF p)) hStat $$ [Hf]
      as %bv ⟨%err, %hb, %herr, Hf⟩
    · iexact Hf
    have hbv : bv = false := by rw [hb]; simp [herr]
    subst hbv
    iapply HΦ
    iexact Hf

end laws

end EtcdGrove
end Perennial
