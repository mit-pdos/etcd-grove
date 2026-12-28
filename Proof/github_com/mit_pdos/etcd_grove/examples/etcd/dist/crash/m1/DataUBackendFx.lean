/- Lean-first (no Rocq counterpart).

**Milestone 1, row D3: `bootstrapBackend(cfg, false)` at the store, from code's pieces** (etcd-grove-d4 hSC, sub-helper
D3b2, 2026-12-11). The low-level `bootstrapBackend.spec` (`Spec/.../etcdserver/bootstrapBackend.lean`) at its first-start
arm, in the crash mode `mfU g` (I-B: the staged payload `KBp`, D3-16), with the open's file input `Fx` code's half of the
claim on `member/snap/db` in `existHalf`'s form (I-F: `fileutil.Exist(cfg.BackendPath())`, `bootstrap.go:323` at the fork
`ffcd2bf6`), its update the store's (`dataOpenGlueU`: the client's `openStep` committed at the open, D3-11), and the
sync law that makes the created file's name durable (`syncBackendDir`, `bootstrap.go:332-340`;
`backend.nameAtFQJ_syncLaw`). The post assembles the opened store (`isDataStoreO`) and the open backend (`backendU … false`):
the record, its `Close` pieces, the rows with the path row `bPathQ` from the open's frame and the tag (I-F: the name is
the open's inode), and `Finalize`'s stage `(false, some (bOpenNames γB))` split ½ (code) / ¼ (`backendU`) / ¼ (the rows).

The pieces of code's side are taken explicitly (`dataBkFx_wp`), so that the handle's realization (`isDataStoreUS`, D3-14)
only has to produce them. The spine arm, the store-level triple and the facade are in `DataUBackendFS.lean`.

Defs tier: lemmas; the callee specs are hypotheses. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpenGlue
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpen
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendExistHalf

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (dataFPn dataBkPath dataView DataPh)

/-! ## The open's frames -/

/-! ## The file input -/

section input
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

theorem dataBkPath_child (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    dataBkPath cfg = child (config.snapDirOf cfg.DataDir') go!"db" := rfl

/-- **Code's half of the claim on `member/snap/db` in `existHalf`'s form** (I-F): the snapshot directory's path and a
share of its call permission, the claim's half (`db` no directory). -/
theorem existHalfPre_ofU [FsNoErrAll] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (R : Roots) (js : Ino)
    (q : Qp) (hs : NamesH) (hfit : DirFits cfg.DataDir') (hnd : ∀ J, hs.cur !! go!"db" ≠ some (.dir J)) :
    osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R (config.snapDirOf cfg.DataDir') DFrac.discard js ∗
      osCallPerm (callKey R (config.snapDirOf cfg.DataDir')) q ∗
      osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ⊢
    bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs := by
  unfold bootstrapBackend.existHalfPre
  rw [onFs_eq]
  iintro ⟨Hi, Hs, Hp, Hc, Hn⟩
  iexists R, config.snapDirOf cfg.DataDir', go!"db", DFrac.discard, q
  iframe Hi Hs Hp Hc Hn
  ipureintro
  exact ⟨rfl, by unfold NameOk; decide, by simp [NameSet.Mem], config.pathFits_backendPathOf hfit, hnd⟩

/-- `existHalf`'s claim as the crash-mode open takes it (`dataOpen0KC`'s input), with code's facts (`BtFOpenC.lean`'s
`existHalfPre_open`). -/
theorem existHalfPre_openU [FsNoErrAll] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (J : Ino) (h : NamesH)
    (Pn : NamesH → IProp GF) (hf : h.cur !! go!"db" = none ∨ ∃ i, h.cur !! go!"db" = some (.file i)) :
    bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) J (1 : Qp).half h ∗ □ Pn h ⊢
      onFs iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (qc : Qp),
        ⌜dataBkPath cfg = child d b ∧ NameOk b ∧
          (h.cur !! b = none ∨ ∃ i, h.cur !! b = some (.file i)) ∧ PathFits (dataBkPath cfg)⌝ ∗
        osInv ∗ osSharedInv R ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
        osNames J (.only [b]) (DFrac.own srvRowShare) h ∗ □ Pn h) := by
  unfold bootstrapBackend.existHalfPre
  rw [onFs_eq, onFs_eq]
  iintro ⟨⟨%R, %dr, %b, %dq, %qc, %hpp, Hi, Hs, Hp, Hc, Hn⟩, #HPn⟩
  obtain ⟨hpath, hb, -, hfit, -⟩ := hpp
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hpath.symm.trans (dataBkPath_child cfg))
    rwa [Fs.baseOf_child' _ _ hb, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  iexists R, dr, go!"db", dq, qc
  simp only [srvRowShare]
  iframe Hi Hs Hp Hc Hn HPn
  ipureintro; exact ⟨hpath, hb, hf, hfit⟩

end input

/-! ## The post -/

section post
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- The tag's inode and code's share of the claim give the record's path row (`DataRestartOpen.lean`'s `dataBPathQ`). -/
theorem dataBPathQU (γd : VDB) (path : GoString) (i0 J : Ino) :
    inoCur (GF := GF) γd (1 : Qp).half.half i0 ∗ onFs (nameAtFQJ path srvRowShare i0 J) ⊢
      bPathQ γd path srvRowShare J := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [bPathQ, onFs_none hfs]
    iintro ⟨-, H⟩
    iexact H
  simp only [bPathQ, onFs_some hfs]
  iintro ⟨Hi, Hn⟩
  iexists i0
  iframe Hn
  rw [show srvRowShare = (1 : Qp).half from rfl]
  iexact Hi

end post

/-! ## The call, in the `dataDirs` arm -/

end Skel
end etcd_dist
end EtcdGrove
end Perennial
