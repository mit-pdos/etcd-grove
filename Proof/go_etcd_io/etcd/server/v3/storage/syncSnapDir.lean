/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/syncSnapDir.lean` (pr-nocrash etcd#22518, 2026-11-27):
at `theFs` (none: the pre is `False`), the name's claim opened (`fileFreeF`): the directory's spine and
call permission for `OpenDir`'s no-error spec, its fd for `Fsync` (whose error needs `¬ FsNoErrIno`,
which `FsNoErrAll` refutes) and the deferred `Close`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.syncSnapDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDirNE
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.FsyncS
public import Proof.os.NsS
public import Perennial.Golang.Theory.Defer

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- A path's parent fits when the path does. -/
private theorem pathFits_parent {d b : GoString} (h : Fs.PathFits (Fs.child d b)) : Fs.PathFits d := by
  obtain ⟨hl, hq⟩ := h
  refine ⟨?_, fun q hq' hl' => hq q (hq'.trans (List.prefix_append _ _).isInfix) hl'⟩
  simp only [Fs.child, List.length_append, List.length_cons] at hl
  omega

theorem storage.syncSnapDir.wp_proof
    (wp_OpenDir : go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specNE (GF := GF) (hG := hG))
    (wp_Fsync : go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specAll (GF := GF) (hG := hG)) :
    storage.syncSnapDir.spec (GF := GF) (hG := hG) := by
  intro d b hb
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.fileFree, onFs_none hfs]
    iintro %Φ ⟨-, H⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.fileFree, onFs_some hfs, fileFreeF]
    obtain ⟨Sio, hino, hpath, hs1, hs2⟩ := nex.ok
    haveI := hs1
    haveI := hs2
    wp_start as ⟨%R, %d', %b', %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩
    obtain ⟨hpe, hb', hnone, hfit⟩ := hp
    have hdd : d' = d := by
      have := congrArg parentOf hpe
      rw [Fs.parentOf_child' _ _ hb, Fs.parentOf_child' _ _ hb'] at this
      exact (Option.some.inj this).symm
    subst hdd
    have hbb : b' = b := (Fs.child_inj hpe).symm
    subst hbb
    have hfd : Fs.PathFits d' := pathFits_parent hfit
    ihave #Hfu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
    · iPkgInit
    wp_auto
    wp_bind (App (Val wrapDefer) _)
    wp_apply wp_with_defer as %defer Hdefer
    try wp_auto
    wp_apply (@wp_OpenDir Sx okx hasx Sio _ _ d' R j dq qc ⟨hpath d', hfd⟩) $$ [Hp Hcp]
      as %f %err ⟨%herr, Hp, Hcp, %fd, Hf, Hfd⟩
    · iframe #; iframe Hp Hcp
    subst herr
    wp_auto
    imod Fs.osLogLb_0 with #Hlb
    wp_apply (@wp_Fsync Sx okx hasx f fd d' (DFrac.own 1) R j .idle 0) $$ [Hf Hfd]
      as %e ⟨Hf, Hfd, He⟩
    · iframe #; iframe Hf Hfd
    icases He with (⟨%he, -⟩ | ⟨%he, -⟩)
    · exact absurd (Fs.fsNoErrOn_of (Ps := fun _ => False) Sio hino (fun _ h => h.elim)) he.2
    subst he
    try wp_auto
    wp_apply os.File.Close.wp_dirS f fd d' j .idle $$ [Hf Hfd] as %e' -
    · iframe #; iframe Hf Hfd
    try wp_auto
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iexists R, d', b', dq, j, qc, h
    iframe Hinv Hsh Hp Hcp Hn
    ipureintro; exact ⟨rfl, hb', hnone, hfit⟩

end proof

end EtcdGrove
end Perennial
