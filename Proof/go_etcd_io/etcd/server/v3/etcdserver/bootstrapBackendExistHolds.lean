/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackendExistHolds.lean` (B1 bridge, 2026-12-04):
`fileutil.Exist(p)` of a name holding the database `D` answers `false` only when no file is there (`D = ∅`). At the
program's file-extension instances (`backend.theFs`; `fileHolds` is `False` without them), by `nameHolds`' cases:
on a file, `os.Stat.wp_proofFileAnySW` fails only where the file system may fail, which `theFs`'s `FsNoErrAll` excludes
on the fitting path (`fsNoErrAt_of_all`), so `Exist` answers `true`; on no file, `os.Stat.wp_proofAbsentS` fails and
`nameHolds` gives `D = ∅`. `Exist.spec` (stated at every file-extension instance: the WAL Link's `fileutil.wp_Exist`)
turns `Stat`'s error into the answer. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendExistHolds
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

theorem bootstrapBackendExistHolds.wp_proof
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG)) :
    bootstrapBackendExistHolds.spec (GF := GF) (hG := hG) := by
  intro p D
  rcases hfs : backend.theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.fileHolds, backend.onFs_none hfs]
    iintro %Φ ⟨-, H⟩ -
    iexfalso; iexact H
  simp only [backend.fileHolds, backend.onFs_some hfs, backend.fileHoldsF]
  iintro %Φ ⟨-, H⟩ HΦ
  icases H with ⟨%R, %d, %b, %dq, %j, %qc, %h, ⟨%hp, %hb, %hfit⟩, #Hinv, #Hsi, Hpath, Hperm, Hn, Hnh⟩
  subst hp
  unfold bbolt.nameHolds
  icases Hnh with (⟨%i, %hi, Hfm⟩ | %hnone)
  · -- a file: `Stat` succeeds (the file system does not fail on the fitting path)
    have hne : FsNoErrAt (child d b) := fsNoErrAt_of_all hfit
    have hStat :
        {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j (.only [b]) (DFrac.own 1) h ∗
            osCallPerm (callKey R d) qc }}
          (App (Val (@! os.Stat)) (Val #(child d b)))
        {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R d dq j ∗
            osNames j (.only [b]) (DFrac.own 1) h ∗ osCallPerm (callKey R d) qc ∗ ⌜err = interface.nil⌝ }} := by
      iintro %Ψ Hpre HΨ
      wp_apply os.Stat.wp_proofFileAnySW d b R j i (.only [b]) dq (DFrac.own 1) h qc hb
        (by simp [NameSet.Mem]) hi $$ Hpre as %fi %err ⟨Hp, Hn, Hperm, Hor⟩
      iapply HΨ
      iframe
      icases Hor with (⟨%fs, %sz, %he, -⟩ | %he)
      · ipureintro; exact he.1
      · ipureintro; exact (he.2 hne).elim
    wp_apply (@hEx Sx okx hasx (child d b) _ _ hStat) $$ [Hpath Hperm Hn]
      as %x ⟨%err, %hx, Hpath, Hn, Hperm, %herr⟩
    · iframe Hpath Hperm Hn; iframe #
    iapply HΦ
    isplitl
    · iexists R, d, b, dq, j, qc, h
      iframe Hpath Hperm Hn
      iframe #
      isplitr
      · ipureintro; exact ⟨rfl, hb, hfit⟩
      ileft
      iexists i
      iframe Hfm
      ipureintro; exact hi
    · ipureintro
      intro hf
      rw [hx, decide_eq_true herr] at hf
      cases hf
  · -- no file: `Stat` fails, and the name holds the empty database
    wp_apply (@hEx Sx okx hasx (child d b) _ _
        (os.Stat.wp_proofAbsentS d b R j (.only [b]) dq (DFrac.own 1) h qc hb (by simp [NameSet.Mem]) hnone.1))
      $$ [Hpath Hperm Hn] as %x ⟨%err, %-, Hpath, Hn, Hperm, %-⟩
    · iframe Hpath Hperm Hn; iframe #
    iapply HΦ
    isplitl
    · iexists R, d, b, dq, j, qc, h
      iframe Hpath Hperm Hn
      iframe #
      isplitr
      · ipureintro; exact ⟨rfl, hb, hfit⟩
      iright
      ipureintro; exact hnone
    · ipureintro; intro _; exact hnone.2

end proof

end EtcdGrove
end Perennial
