/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackendExistNamed.lean` (B4-R R4 task 4, 2026-12-06):
`fileutil.Exist(p)` of a name naming the file `i`, at code's fraction of its claim, answers `true`. At the program's
file-extension instances (`backend.theFs`; the claim is `False` without them): `os.Stat.wp_proofFileAnySW` (any fraction of
the entry's claim) fails only where the file system may fail, which `theFs`'s `FsNoErrAll` excludes on the fitting path
(`fsNoErrAt_of_all`), so `Stat` succeeds and `Exist.spec` (the WAL Link's `fileutil.wp_Exist`) answers `true`.
`bootstrapBackendExistHolds.wp_proof`'s file case at a fraction. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendExistNamed
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Proof.os.StatS
public import Proof.os.StatNE
public import Proof.runtime.RootClaim

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootstrapBackendExistNamed.wp_proof
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG)) :
    bootstrapBackendExistNamed.spec (GF := GF) (hG := hG) := by
  intro p q i J
  rcases hfs : backend.theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.onFs_none hfs]
    iintro %Φ ⟨-, H⟩ -
    iexfalso; iexact H
  simp only [backend.onFs_some hfs, backend.nameAtFQJ]
  iintro %Φ ⟨-, H⟩ HΦ
  icases H with ⟨%R, %d, %b, %dq, %qc, %h, ⟨%hp, %hb, %hi, %hfit⟩, #Hinv, #Hsi, Hpath, Hperm, Hn⟩
  subst hp
  have hne : FsNoErrAt (child d b) := fsNoErrAt_of_all hfit
  have hStat :
      {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq J ∗ osNames J (.only [b]) (DFrac.own q) h ∗
          osCallPerm (callKey R d) qc }}
        (App (Val (@! os.Stat)) (Val #(child d b)))
      {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R d dq J ∗
          osNames J (.only [b]) (DFrac.own q) h ∗ osCallPerm (callKey R d) qc ∗ ⌜err = interface.nil⌝ }} := by
    iintro %Ψ Hpre HΨ
    wp_apply os.Stat.wp_proofFileAnySW d b R J i (.only [b]) dq (DFrac.own q) h qc hb
      (by simp [NameSet.Mem]) hi $$ Hpre as %fi %err ⟨Hp, Hn, Hperm, Hor⟩
    iapply HΨ
    iframe
    icases Hor with (⟨%fs, %sz, %he, -⟩ | %he)
    · ipureintro; exact he.1
    · ipureintro; exact (he.2 hne).elim
  wp_apply (@hEx Sx okx hasx (child d b) _ _ hStat) $$ [Hpath Hperm Hn]
    as %x ⟨%err, %hx, Hpath, Hn, Hperm, %herr⟩
  · iframe Hpath Hperm Hn; iframe #
  rw [hx, decide_eq_true herr]
  iapply HΦ
  iexists R, d, b, dq, qc, h
  iframe Hpath Hperm Hn
  iframe #
  ipureintro; exact ⟨rfl, hb, hi, hfit⟩

end proof

end EtcdGrove
end Perennial
