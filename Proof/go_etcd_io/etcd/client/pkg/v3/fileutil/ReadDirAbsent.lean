/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/ReadDirAbsent.lean`, over
`os.Open.wp_absentS` (`Proof/os/NsAbsentS.lean`). Lean-first.
-/
module

public import Proof.errors.OsErr
public import Proof.errors.ErrReadable
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDirAbsent
public import Spec.errors.IsPathErrnoTerm
public import Proof.os.NsChildS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os.Assumptions] [go.BasicIntoValInj]

/-- `specAbsent`, and a program can read the error (`errReadable`; p2-su-err, 2026-12-24). -/
theorem go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.wp_proofAbsentRd
    (wp_Term : errors.IsPathErrnoTerm.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.specAbsentRd (GF := GF) (hG := hG) := by
  intro d b R j dq qc N dqn h hb hN hi
  wp_start as ⟨#Hos, #Hsi, #Hpkg, Hp, Hperm, Hn⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_method_call
  wp_auto
  ihave IH : iprop("i" ∷ i_ptr ↦ W64 0) $$ [i]
  · simp only [named]; iframe
  wp_for IH
  wp_apply os.Open.wp_proofAbsentErrS d b R j N dq dqn h qc hb hN hi $$ [Hp Hn Hperm]
    as %f %err ⟨Hp, Hn, Hperm, %e, %he, #Herr⟩
  · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  ihave %herr := os.errnoPathErr_ne err e $$ Herr
  ihave #Hosp : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  cases err with
  | nil => exact absurd rfl herr
  | ok ie =>
  wp_auto
  iapply HΦ
  iframe
  isplitr
  · ipureintro; exact herr
  isplitl []
  · iapply (os.errnoPathErr_fmtErrorOkOrNil _ e he.1) $$ Hsys Herr
  isplitl []
  · iapply (wp_Term _ e he.1) $$ Hosp Herr
  · iapply (errnoPathErr_osErr errReadable _ e he.1) $$ Hsys Herr

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.wp_proofAbsent
    (wp_Term : errors.IsPathErrnoTerm.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.specAbsent (GF := GF) (hG := hG) := by
  intro d b R j dq qc N dqn h hb hN hi
  iintro %Φ Hpre HΦ
  wp_apply (go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.wp_proofAbsentRd wp_Term d b R j dq qc N dqn h hb hN hi) $$ Hpre as %r %err ⟨H1, H2, H3, H4, H5, H6, -⟩
  iapply HΦ
  iframe H1 H2 H3 H4 H5 H6

end proof

end EtcdGrove
end Perennial

end
