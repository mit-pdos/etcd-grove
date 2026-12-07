/-
Lean-first (no Rocq counterpart).

The proof of `defragdb` (W5).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.defragdb
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.rollback
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLemmas
public import Spec.go_etcd_io.bbolt.DB__Begin
public import Spec.go_etcd_io.bbolt.Tx__Cursor
public import Spec.go_etcd_io.bbolt.Tx__Bucket
public import Spec.go_etcd_io.bbolt.Tx__CreateBucketIfNotExists
public import Spec.go_etcd_io.bbolt.Tx__Commit
public import Spec.go_etcd_io.bbolt.Cursor__First
public import Spec.go_etcd_io.bbolt.Cursor__Next
public import Spec.go_etcd_io.bbolt.Bucket__ForEach
public import Spec.go_etcd_io.bbolt.Bucket__Put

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

/-- The read update of a holder of a share of the committed data: it reads its own share. -/
theorem defrag_readAU [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (γ : bbolt.BoltName) (q : Qp) (D : Data) (ν : Nat) :
    bbolt.boltStateV (GF := GF) γ q D ν ⊢
      AU <{ ∃∃ (q' : Qp) (D' : Data) (ν' : Nat), bbolt.boltStateV γ q' D' ν' }> @ ⊤ \ ↑γ.ns, ∅
        <{ bbolt.boltStateV γ q' D' ν',
           COMM (fun p : Data × Nat => iprop(⌜p = (D, ν)⌝ ∗ bbolt.boltStateV γ q D ν)) (D', ν') }> := by
  iintro H
  iauintro
  unfold atomic_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists q, D, ν
  iframe H
  isplit
  · iintro H; imod Hcl with -; imodintro; iexact H
  · iintro H; imod Hcl with -; imodintro; iframe H; ipureintro; rfl

/-- A read update committed by its holder (`Begin(false)`'s error arm). -/
theorem defrag_readAU_self [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (γ : bbolt.BoltName) (Q : Data × Nat → IProp GF) :
    bbolt.ncAUd false (fun Q' => iprop(AU <{ ∃∃ (q' : Qp) (D' : Data) (ν' : Nat),
        bbolt.boltStateV (GF := GF) γ q' D' ν' }> @ ⊤ \ ↑γ.ns, ∅
        <{ bbolt.boltStateV γ q' D' ν', COMM Q' (D', ν') }>)) Q ⊢ |={⊤}=> ∃ Dν, Q Dν := by
  iintro H
  dsimp only [bbolt.ncAUd]
  ihave Hacc := aupd_aacc $$ H
  ihave Hacc := atomic_acc_mask_weaken (Eo2 := ⊤) CoPset.subseteq_top $$ Hacc
  irevert Hacc
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iintro Hacc
  imod Hacc with ⟨%q, %D, %ν, Hs, Hcl⟩
  icases Hcl with ⟨-, Hcl⟩
  imod Hcl $$ Hs with HQ
  imodintro
  iexists (D, ν)
  iexact HQ

theorem defragdb.wp_proof
    (hBegin : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (hCursor : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Cursor.spec (GF := GF) (hG := hG))
    (hFirst : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Cursor.First.spec (GF := GF) (hG := hG))
    (hNext : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Cursor.Next.spec (GF := GF) (hG := hG))
    (hBucket : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (hCreate : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.CreateBucketIfNotExists.spec (GF := GF) (hG := hG))
    (hFE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Bucket.ForEach.spec (GF := GF) (hG := hG))
    (hPut : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Bucket.Put.spec (GF := GF) (hG := hG))
    (hCommit : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Commit.spec (GF := GF) (hG := hG))
    (wp_rollback : rollback.spec (GF := GF) (hG := hG)) :
    defragdb.spec (GF := GF) (hG := hG) := by
  intro _ _ _ odb tmpdb γo γt q D ν limit hfits
  wp_start as ⟨#Hio, Ho, Hlvl, #Hit, Ht⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  have hB1 := hBegin false tmpdb γt true (fun _ => iprop(emp))
  simp only [↓reduceIte] at hB1
  wp_apply hB1 $$ [$Hit] as %tmptx %err Hb
  icases Hb with (⟨%Herr, #Httdb, %D0, Htt⟩ | ⟨⟨%Herr, %Hnull⟩, -, -⟩)
  rotate_left
  · -- the first `Begin(true)` failed
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    try wp_auto
    iapply HΦ
    iframe Ho Hlvl
    iright
    isplitr; · ipureintro; exact Herr
    iexists ∅
    iexact Ht
  subst Herr
  try wp_auto
  ihave Hau := defrag_readAU γo q D ν $$ Ho
  have hB2 := hBegin false odb γo false (fun p : Data × Nat => iprop(⌜p = (D, ν)⌝ ∗ bbolt.boltStateV γo q D ν))
  wp_apply hB2 $$ [Hlvl Hau] as %tx %err Hb
  · iframe Hio
    isimp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hlvl Hau
  icases Hb with (⟨%Herr, #Htxdb, %Dr, Htx⟩ | ⟨⟨%Herr, %Hnull⟩, -, Hback⟩)
  rotate_left
  · -- `Begin(false)` failed
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    try isimp only [Bool.false_eq_true, ↓reduceIte] at Hback
    icases Hback with ⟨Hlvl, Hau⟩
    iapply fupd_wp
    imod defrag_readAU_self γo _ $$ Hau with ⟨%Dν, %hDν, Ho⟩
    imodintro
    try wp_auto
    wp_apply wp_rollback tmptx γt (bbolt.TxView.wr D0) $$ [$Htt] as ⟨-, -⟩
    try wp_auto
    iapply HΦ
    iframe Ho Hlvl
    iright
    isplitr; · ipureintro; exact Herr
    iexists ∅
    iexact Ht
  subst Herr
  try isimp only [Bool.false_eq_true, ↓reduceIte] at Htx
  icases Htx with ⟨Htx, %ν', ⟨%hDν, Ho⟩, -⟩
  try wp_auto
  sorry

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
