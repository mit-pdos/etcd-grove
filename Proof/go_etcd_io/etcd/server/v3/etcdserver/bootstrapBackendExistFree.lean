/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackendExistFree.lean` (B1 bridge, 2026-12-04):
`fileutil.Exist(p)` of a free name answers `false`. At the program's file-extension instances (`backend.theFs`;
`fileFree` is `False` without them), the free name's claim (`fileFreeF`) is `os.Stat.wp_proofAbsentS`'s premise, and
`Exist.spec` (stated at every file-extension instance: the WAL Link's `fileutil.wp_Exist`) turns `Stat`'s error
into `false`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendExistFree
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Proof.os.StatS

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

theorem bootstrapBackendExistFree.wp_proof
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG)) :
    bootstrapBackendExistFree.spec (GF := GF) (hG := hG) := by
  intro p
  rcases hfs : backend.theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.fileFree, backend.onFs_none hfs]
    iintro %Φ ⟨-, H⟩ -
    iexfalso; iexact H
  simp only [backend.fileFree, backend.onFs_some hfs, backend.fileFreeF]
  iintro %Φ ⟨-, H⟩ HΦ
  icases H with ⟨%R, %d, %b, %dq, %j, %qc, %h, ⟨%hp, %hb, %hn, %hfit⟩, #Hinv, #Hsi, Hpath, Hperm, Hn⟩
  subst hp
  wp_apply (@hEx Sx okx hasx (child d b) _ _
      (os.Stat.wp_proofAbsentS d b R j (.only [b]) dq (DFrac.own 1) h qc hb (by simp [NameSet.Mem]) hn))
    $$ [Hpath Hperm Hn] as %x ⟨%err, %hx, Hpath, Hn, Hperm, %herr⟩
  · iframe Hpath Hperm Hn; iframe #
  have hx' : x = false := by rw [hx]; exact decide_eq_false herr
  subst hx'
  iapply HΦ
  iexists R, d, b, dq, j, qc, h
  iframe Hpath Hperm Hn
  iframe #
  ipureintro; exact ⟨rfl, hb, hn, hfit⟩

end proof

end EtcdGrove
end Perennial
