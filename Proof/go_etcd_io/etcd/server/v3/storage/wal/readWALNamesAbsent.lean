/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/readWALNamesAbsent.lean`, over
`fileutil.ReadDir.specAbsent` and `fmt.ErrorfErrs.spec`. Lean-first.
-/
module

public import Spec.fmt.ErrorfWraps
public import Proof.errors.ErrReadable
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.readWALNamesAbsent
public import Spec.fmt.ErrorfErrsTerm
public import Proof.errors.ErrTree

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- `specAbsent`, and a program can read the error (`errReadable`; p2-su-err, 2026-12-24). -/
theorem go_etcd_io.etcd.server.v3.storage.wal.readWALNames.wp_proofAbsentRd
    (HRead : go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.specAbsentRd (GF := GF) (hG := hG))
    (HErrorf : fmt.ErrorfWraps.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.readWALNames.specAbsentRd (GF := GF) (hG := hG) := by
  intro lg d b R j dq qc N dqn h hb hN hi
  wp_start as ⟨#Hlg, #Hos, #Hsi, Hp, Hperm, Hn⟩
  wp_auto
  wp_apply HRead d b R j dq qc N dqn h hb hN hi $$ [Hp Hperm Hn]
    as %r %err ⟨Hp, Hperm, Hn, %herr, #Herr, #Hterm, #Hrd⟩
  · isplitl []
    · iexact Hos
    isplitl []
    · iexact Hsi
    isplitl []
    · iPkgInit
    iframe
  cases err with
  | nil => exact absurd rfl herr
  | ok ie =>
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  wp_apply HErrorf _ _ [GoInterface.ok ie] [ie] ie ?wf ?ww (by simp) $$ [Hasl] as %err2 ⟨#Herr2, #Hw2⟩
  case wf => errargs_wf
  case ww => wraps_err
  · iframe
    iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => errOk (GF := GF) e)).2
    iapply errOk_of_fmtErrorOkOrNil
    iexact Herr
  try wp_auto
  iapply HΦ
  iframe
  iexists err2
  isplitr
  · ipureintro; rfl
  isplitl []
  · iexact Herr2
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  isplitl []
  · iapply (errIsTerm_of_tree (GoInterface.ok err2)) $$ Herrs
    iapply errTreeTerm_wrapsTo err2 _; iframe Hw2 Hterm
  · iapply errReadable_wrapsTo err2 _; iframe Hw2 Herr2 Hrd

theorem go_etcd_io.etcd.server.v3.storage.wal.readWALNames.wp_proofAbsent
    (HRead : go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.specAbsentRd (GF := GF) (hG := hG))
    (HErrorf : fmt.ErrorfWraps.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.readWALNames.specAbsent (GF := GF) (hG := hG) := by
  intro lg d b R j dq qc N dqn h hb hN hi
  iintro %Φ Hpre HΦ
  wp_apply (go_etcd_io.etcd.server.v3.storage.wal.readWALNames.wp_proofAbsentRd HRead HErrorf lg d b R j dq qc N dqn h hb hN hi) $$ Hpre as %r %err ⟨H1, H2, H3, %e, %h, H4, H5, -⟩
  iapply HΦ
  iframe H1 H2 H3
  iexists e; iframe H4 H5; ipureintro; exact h

end proof

end EtcdGrove
end Perennial

end
