/-
Lean-first (no Rocq counterpart).

The proof of `end`: without `commit`, `rollback` (`rollback.spec`); with it, `tx.Commit()` (bbolt's
`Tx.Commit.spec`, crash-aware, in its resource-to-update form) with `R := srvCell sn q (.live c) ∗ lpC tok ∗
askedCommit tok t` and the wand the commit LP (`srvCommit.law`, at the data `T.base` to `T.cur`): on success
the commit's post (`commitPost`: the cell back, the log ending with `tok`'s commit) and `Commit`'s synced mark
make the event durable (`srvRaise.law`); on an error the cell comes back either from the commit's post (the
update fired: the meta page written before the error) or from `R` itself (not fired).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.end_
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.rollback
public import Spec.go_etcd_io.bbolt.Tx__Commit
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem «end».wp_proof
    (wp_rollback : rollback.spec (GF := GF) (hG := hG))
    (hCommit : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Commit.spec (GF := GF) (hG := hG))
    (hCommitLaw : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      srvCommit.law (GF := GF) (hG := hG))
    (hRaise : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      srvRaise.law (GF := GF) (hG := hG)) :
    «end».spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx cm g sn c q tok t T
  wp_start as ⟨Htx, Hcm⟩
  try simp only [codeOK, codeErr]
  cases cm
  · -- `rollback`
    isimp only [Bool.false_eq_true, ↓reduceIte] at Hcm
    wp_auto
    wp_apply wp_rollback tx c.γ T $$ [$Htx] as Hpost
    try wp_auto
    iapply HΦ
    isimp only [Bool.false_eq_true, ↓reduceIte]
    icases Hpost with ⟨Hdone, Hlv⟩
    iframe Hdone Hlv
    ipureintro; rfl
  · isimp only [↓reduceIte] at Hcm
    icases Hcm with ⟨%hpre, #Hgen, Hcell, HlpC, Hask⟩
    obtain ⟨hrw, hwr, hcm, hS, hv⟩ := hpre
    ihave #Hgen' := Hgen
    unfold srvGenCtx
    icases Hgen' with ⟨#Hsrv, #Hlog, #Hclk, %hγ, -, -⟩
    wp_auto
    wp_apply (hCommit true tx c.γ T (commitPost sn g c q tok t T.base)
        iprop(srvCell sn q (.live c) ∗ lpC tok ∗ askedCommit tok t))
      $$ [Htx Hcell HlpC Hask] as %err ⟨Hdone, -, -, Hpost⟩
    · iframe Htx Hcell HlpC Hask
      isplitr
      · ipureintro; exact hrw
      iintro ⟨Hcell, HlpC, Hask⟩
      iapply (hCommitLaw g sn c q tok t T.base T.cur hγ.1 ⟨hwr, hcm⟩ hS hv)
      iframe Hsrv Hlog Hclk Hcell HlpC Hask
    icases Hpost with (⟨%He, %ν, HQ, #Hsy⟩ | ⟨%He, HR⟩)
    · -- committed and synced: the event durable
      subst He
      unfold commitPost
      icases HQ with ⟨Hcell, %es0, %τ, #Hlb, #Hτ, %hD⟩
      iapply (wp_ncfupd _ _ (by rfl))
      unfold ncfupd
      iintro Hnc
      ihave Hraise := hRaise g sn c q (es0 ++ [Ev.commit tok t τ]) ν
        (by rw [nCommits_append]; exact hD.2) $$ [$Hsrv $Hlog $Hcell $Hlb $Hsy]
      imod Hraise $$ Hnc with ⟨Hnc, Hcell, #Hdur⟩
      imodintro
      iframe Hnc
      try wp_auto
      iapply HΦ
      isimp only [↓reduceIte]
      iframe Hdone Hcell
      isplitr
      · ipureintro; left; rfl
      iintro %_
      iexists es0, τ
      iframe Hdur Hτ
      ipureintro; exact hD.1.symm
    · -- an error: the cell back from the commit's post or from `R`
      obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
        cases err with
        | nil => exact absurd rfl He
        | ok ei => exact ⟨ei, rfl⟩
      try wp_auto
      iapply HΦ
      isimp only [↓reduceIte]
      iframe Hdone
      ihave Hcell : srvCell sn q (.live c) $$ [HR]
      · icases HR with (⟨%ν, HQ⟩ | ⟨Hcell, -, -⟩)
        · unfold commitPost
          icases HQ with ⟨Hcell, -⟩
          iexact Hcell
        · iexact Hcell
      iframe Hcell
      isplitr
      · ipureintro; right; rfl
      iintro %h
      iexfalso; ipureintro
      exact absurd h (by unfold cOK; decide)

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
