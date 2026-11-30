/-
Lean-first (no Rocq counterpart).

# An owned `*Undo`'s field stores (#68 H1 P2, 2026-11-29)

`LogDelete` and `SnapStore` set the `Keep` and `Suffix` of `Pre`'s fresh result before `Remember`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- `pre.Keep = w` on an owned `*Undo`: `{ u with keep := w }`. -/
theorem wp_set_undo_keep (q : Loc) (u : Undo) (w : w64) :
    {{ undoOwn (GF := GF) q u }}
      (App (Val (GoInstruction (GoStore go.int)))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.Undo, go!"Keep"]) #w)))
    {{ RET #(); undoOwn q { u with keep := sint.Z w } }} := by
  iintro %Φ Hq HΦ
  iunfold undoOwn at Hq
  icases Hq with ⟨%g, Hp, %Hr, #Hsf, #Hsn, #Hm, #Hv⟩
  icases (github_com.hashicorp.raft.examples.antithesis.check.Undo.Undo_access_store_Keep (GF := GF) q g w).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold undoOwn
  iexists _
  iframe Hp
  isplitr
  · ipureintro
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := Hr
    exact ⟨h1, h2, h3, rfl, h5, h6⟩
  iframe Hsf Hsn Hm Hv

/-- `pre.Suffix = sl` on an owned `*Undo`: `{ u with suffix := l }`. -/
theorem wp_set_undo_suffix (q : Loc) (u : Undo) (sl : GoSlice) (l : List Entry) :
    {{ undoOwn (GF := GF) q u ∗ logRO sl l }}
      (App (Val (GoInstruction (GoStore (go.GoType.SliceType github_com.hashicorp.raft.examples.antithesis.check.Entry.ty))))
        (Val (PairV #(q.[github_com.hashicorp.raft.examples.antithesis.check.Undo, go!"Suffix"]) #sl)))
    {{ RET #(); undoOwn q { u with suffix := l } }} := by
  iintro %Φ ⟨Hq, #Hl⟩ HΦ
  iunfold undoOwn at Hq
  icases Hq with ⟨%g, Hp, %Hr, #Hsf, #Hsn, #Hm, #Hv⟩
  icases (github_com.hashicorp.raft.examples.antithesis.check.Undo.Undo_access_store_Suffix (GF := GF) q g sl).access_strict
    $$ Hp with ⟨Hfld, Hclose⟩
  wp_apply IntoValTyped.wp_store _ _ _ $$ Hfld as Hfld
  ihave Hp := Hclose $$ Hfld
  iapply HΦ
  iunfold undoOwn
  iexists _
  iframe Hp
  isplitr
  · ipureintro; exact Hr
  iframe Hl Hsn Hm Hv

end laws

end HraftCheck
end EtcdGrove
end Perennial
