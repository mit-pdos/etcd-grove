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

section handle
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
unallocated names. This records the obstruction in the former law. -/
theorem bootCert_FDU_zero (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF)
    (h : ∀ γd, ⊢ (FDU c img p lim L).openCertU γd) : ⊢ (False : IProp GF) :=
  (h 0).trans (openCertU_zero c img p lim L)

/-- I-F, I-B. The handle fixes the backend generation. The producer needs
the hook law only at the names in this handle, and the call retains both
the invariant and the pre-open resources at those same names. -/
theorem bootCert_FDU_iff (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (p : BackendPU GF) (limit : w64) (L : GooseLocalGS GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    bootCert.law (FDU c img p limit L) ↔
      ∀ (γd : GName) (g : DataGU), gnAt g γd →
        dataStoreInvU c (img L) g γd ∗ dataCodePreUS c (img L) g ⊢
        (dataStoreInvU c (img L) g γd ∗ dataCodePreUS c (img L) g) ∗
        □ ∀ lim : w64, openCertDefU p.cl lim g := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  simp only [bootCert.law, FDU, openCertU, isDataStoreUS]
  constructor
  · intro h γd g hg
    iintro H
    ihave Hboth := h γd $$ [H]
    · iexists g
      iframe H
      ipureintro; exact hg
    icases Hboth with ⟨⟨%g₁, %hg₁, Hinv, Hpre⟩, ⟨%g₂, %hg₂, Hcert⟩⟩
    obtain rfl := gnAt_agree hg hg₁
    obtain rfl := gnAt_agree hg hg₂
    iframe
  · intro h γd
    iintro ⟨%g, %hg, H⟩
    ihave ⟨H, Hcert⟩ := h γd g hg $$ H
    isplitl [H]
    · iexists g
      iframe H
      ipureintro; exact hg
    · iexists g
      iframe Hcert
      ipureintro; exact hg

end handle

open backend go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- I-F, I-B. A consequence of the precise open certificate requested by W02.
Before Finalize it constrains every batch observation at the selected mask,
even for arbitrary backend names. No old database pair has to be supplied. -/
theorem openCertDefU_before_finalize
    (cl : Cluster) (lim : w64) (g : DataGU) (i0 : Ino)
    (γA : ApplyNames) (π : ApplyPhys) (γB : BNames) (gx : GName)
    (Ir : BNames → IProp GF) (S : Data) (X : VData) :
    let P := bootP lim
    let O := obsInX γB P (mvcc.api.mvccW gx)
      (batchLockInv (γA.withPh (futPhys π γB)) (metaTMR cl (futPhys π γB) γB P (Ir γB))) S X
    openCertDefU cl lim g -∗ preFinG g.γpf -∗ O ={(⊤ ∖ ↑γB.db.ns) ∖ ↑cmtN}=∗
      preFinG g.γpf ∗ O ∗ ⌜bootStageB S ∧ bkPreImageU S⌝ := by
  intro P O
  iintro #Hcert Hp Ho
  iunfold openCertDefU at Hcert
  ihave #Hlaw := Hcert $$ %i0
  iunfold bootIcLaw at Hlaw
  ihave #Hc := Hlaw $$ %γA %π %γB %gx %Ir
  isimp only [kbIcM, mfU, BModeF.at] at Hc
  iunfold kbCmtLaw at Hc
  ihave #Hstep := Hc $$ %(∅ : Data) %(∅ : Data) %S %X
  imod Hstep $$ [] [Ho] [] with ⟨HK, Ho⟩
  · iunfold KBp
    isplitr
    · ipureintro; exact ⟨bootStageB_empty, bootStageB_empty⟩
    iright; ipureintro; exact ⟨Or.inl rfl, Or.inl rfl⟩
  · iexact Ho
  · iintro !>; itrivial
  iunfold KBp at HK
  icases HK with ⟨%hidx, (Hs | %hpre)⟩
  · iexfalso; iapply preFinG_finShotG $$ [Hp Hs]; iframe Hp Hs
  imodintro
  iframe Hp Ho
  ipureintro; exact ⟨hidx.2, hpre.2⟩

end Perennial.EtcdGrove.etcd_dist.Skel
