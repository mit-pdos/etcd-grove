/- Lean-first (no Rocq counterpart).

**Milestone 1, the data directory's first at-rest representation (`facade_restFirst.law`'s data part; etcd-grove-d4
hSC, 2026-12-11).** A first start's data directory is the empty directory `dd` on the machine (`RD0U`: the whole claim
on it, no `member` in it, at most a leftover `.touch` probe; `server/config/config.go:300-352`); with the member's
request-id prefix token (`idPfxTok`, `idutil/Defs.lean:569`; decision R1) and the snapshot directory's empty receipts'
authority at `γsd` (the start's `memberSlice`), it is `RestDU` at `DA.fresh`: `dataIdleFresh`'s first arm, the prefix's
invariant allocated (`idPfxInv_alloc`).

Defs tier: a ghost-only lemma; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURest

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend

section first
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The empty data directory of a first start, on the machine** (`RD0` of `facade_restFirst.law`; the files' part of
the start's share): at the machine's roots `R` (existential, `ServerStart`'s), the data directory a root `jd` of them, its names settled, holding nothing but possibly a
leftover `.touch` probe, with the whole claim on it, and its root rights (`dataRootU`: the shared invariant, the
root's path claim and whole call permission, and the generation's `osInv` and `osAboveInv`, F-D4-4; the start's `memberAreasFresh0`, `compFirstRows`' data part). -/
def RD0U (c : DataNU) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ (R : Roots) (jd : Ino) (h : NamesH),
    ⌜(c.dd, jd) ∈ R ∧ namesSettled jd h ∧ namesIn h [go!".touch", go!"member"] ∧
      h.cur !! go!"member" = none⌝ ∗
    touchLeft h ∗ osNames (L := Robust.atCtxD L) jd (.except []) (DFrac.own 1) h ∗
    osInv (L := Robust.atCtxD L) ∗ osAboveInv (L := Robust.atCtxD L) ∗ osSharedInv (L := Robust.atCtxD L) R ∗ osPathS (L := Robust.atCtxD L) R c.dd (DFrac.own 1) jd ∗
    osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) 1)

/-- **The data directory's first at-rest representation** (`facade_restFirst.law`'s data part). -/
theorem restFirstU (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ RD0U c L -∗ idPfxTok c.gen c.pfx -∗ ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) ={⊤}=∗
      RestDU c img L DA.fresh := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H0 Ht Ha
  iunfold RD0U at H0
  icases H0 with ⟨%R, %jd, %h, %hp, Htl, Hn, #Hos, #Hab, #Hsi, Hp, Hcp⟩
  obtain ⟨hR, hset, hin, hm⟩ := hp
  imod idPfxInv_alloc c.gen c.pfx ⊤ $$ Ht with #Hpi
  imodintro
  iunfold RestDU
  iunfold RestDUi
  isplitr
  · ipureintro
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro D hD
    simp [DA.fresh] at hD
  isplitl [Htl Hn Ha Hp Hcp]
  · iexists R
    isplitl [Htl Hn Ha]
    · iunfold dataIdleU
      iexists jd, h, false
      isplitr; · ipureintro; exact ⟨hR, hset⟩
      isplitr; · ipureintro; exact hin
      iframe Htl
      ileft
      iframe Hn
      isplitr; · ipureintro; exact ⟨hm, rfl, rfl⟩
      have e : (c.toN R).γd = c.γsd := rfl
      rw [e]
      iexact Ha
    · iunfold dataRootU
      iframe Hos Hab Hsi
      iexists jd
      iframe Hp
      ileft; iexact Hcp
  · iexact Hpi

end first

end Skel
end etcd_dist
end EtcdGrove
end Perennial
