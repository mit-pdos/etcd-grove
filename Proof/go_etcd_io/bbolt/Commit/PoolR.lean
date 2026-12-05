/-
The page pool's lease from a commit update (U11i, `notes/bbolt-proof-plan.md`): a resource that
gives the client's commit update over `boltState` (`Commit_err`'s `P`) is a `poolR` (`Inv/Bolt`):
opening the update gives the whole of `boltState`, so the whole validity token `B.bq`, which
excludes another whole token. `Commit` lends it to `spill` and `commitFreelist`, whose
`allocate` lends it to the page pool's `New`.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Bolt
public import Spec.go_etcd_io.bbolt.Api

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section poolr
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A commit update excludes any share of the validity token**: open it, its `boltState` holds
`B.bq` whole. -/
theorem au_excl_bq (B : BNs) (N : Namespace) (β : Data → Nat → IProp GF)
    (Q : Data → Nat → IProp GF) (q : Qp) :
    AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateVDef (GF := GF) B 1 D' ν }> @ ⊤ \ ↑N, ∅
        <{ β D' ν, COMM Q D' ν }> ∗ ghostVar B.bq q () ={⊤ \ ↑N}=∗ False := by
  iintro ⟨Hau, Hbq⟩
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%D', %ν, Hx, -⟩
  unfold boltStateVDef
  icases Hx with ⟨-, Hbq', -⟩
  ihave %h := ghostVar_valid_2 B.bq () q () 1 $$ Hbq Hbq'
  exfalso
  have h1 := h.1
  have h2 := q.2
  rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h1
  grind

/-- **A carrier of a commit update is a page-pool lease** (`poolR`); a crash-aware update (`ncAU`,
`nc = true`) opens with the crash-token update's `notCrashed`. -/
theorem poolR_of_au (nc : Bool) (B : BNs) (N : Namespace) (β : Data → Nat → IProp GF)
    (Q : Nat → IProp GF) (P : IProp GF)
    (hP : P ⊢ ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateVDef (GF := GF) B 1 D' ν }> @ ⊤ \ ↑N, ∅
        <{ β D' ν, COMM Q' (ν + 1) }>)) Q) :
    P ⊢ poolR B.bq N P := by
  iintro HP
  unfold poolR
  iframe HP
  imodintro
  iintro %q ⟨HP, Hbq⟩
  ihave Hau := hP $$ HP
  cases nc
  · iapply ncfupd_of_fupd
    iapply au_excl_bq B N β (fun _ ν => Q (ν + 1)) q $$ [Hau Hbq]
    iframe
  · iintro Hnc
    ihave Hau := Hau $$ Hnc
    imod au_excl_bq B N β (fun _ ν => iprop(notCrashed ∗ Q (ν + 1))) q $$ [Hau Hbq] with H
    · iframe
    iexfalso; iexact H

end poolr

end bbolt
end EtcdGrove
end Perennial
