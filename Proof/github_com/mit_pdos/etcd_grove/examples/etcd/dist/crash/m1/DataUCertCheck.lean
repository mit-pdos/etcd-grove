/- I-F. Check the domain of the certificate law against the name encoding
used by the first-start data store. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs

/-- I-F. No allocation of a data store names the generation zero. -/
theorem gnAt_ne_zero (g : DataGU) (γd : GName) (h : gnAt g γd) : γd ≠ 0 := by
  obtain ⟨k, rfl⟩ := h
  exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le k) (gnEnc_ge g.code k))

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- I-F. The certificate of the first-start data store cannot hold at
zero, regardless of the backend's commit law. -/
theorem openCertU_zero (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF) :
    (FDU c img p lim L).openCertU 0 ⊢ (False : IProp GF) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  simp only [FDU, openCertU]
  iintro ⟨%g, %hg, -⟩
  exact absurd rfl (gnAt_ne_zero g 0 hg)

/-- I-F. The unrestricted walk premise requests certificates even for
unallocated names. This is a check of the existing premise's domain. -/
theorem bootCert_FDU_zero (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF)
    (h : bootCert.law (FDU c img p lim L)) : ⊢ (False : IProp GF) :=
  (h 0).trans (openCertU_zero c img p lim L)

end Perennial.EtcdGrove.etcd_dist.Skel
