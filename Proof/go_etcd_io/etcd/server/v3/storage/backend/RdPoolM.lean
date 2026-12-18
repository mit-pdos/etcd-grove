/- Lean-first (no Rocq counterpart).
**`newPostKP` at the backend's mode tag** (d4-hSC, 2026-12-10): the constructor's pooled post with its stop
channels at the tag `t` (`isStopChansM … t`), as `newPostKM` is `newPostK`'s. The plain `newPostKP` is the tag
`none`'s (`newPostKP_eq_M`, `rfl`); a crash-mode first start's `bootstrap` opens at `some i0`, whose stop channels
are not the plain ones (`bModeTag`), so the open laws over `newPostKP` do not apply to it. Only what `Close` gives
back differs between the tags (`bClosedM`); the store's open (`mvcc.api.etcdStorage_openM.law`) only passes the
stop channels through.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RdPool

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode

section poolLC
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **`newPostKP` at the mode tag `t`**: its stop channels at `t` (`isStopChansM`). -/
def newPostKPM (γ : BNames) (P : BParams) (W Pk K : BNames → IProp GF) (b : Loc) (D : Data)
    (t : Option Fs.Ino)
    -- (I-B, I-L; D67 lead 14, G1) the batch lock's installed `Pr` and the hook's certificate `Hk`, as `newPostKM`'s
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(isBackendS γ P (W γ) (Pk γ) (Pk γ) iprop(True) b (Pr γ) (Hk γ) ∗ isStopChansM γ P (W γ) (Pk γ) b t (Pr γ) ∗ K γ ∗
    bViewC γ 1 (vData P (D, ⟨∅, W64 0⟩)) true ∗ plHook γ func.nil ∗
    rbOwn γ (rbData P D) ∗ rdPool γ P b ∗ rdAuth γ P b ∗ rdStock γ P b ∗
    dlInit γ ∗ fkCl γ P D ∗ srSlot γ b)

/-- The plain pooled post is the tag `none`'s (`isStopChans` is `isStopChansM … none`). -/
theorem newPostKP_eq_M (γ : BNames) (P : BParams) (W Pk K : BNames → IProp GF) (b : Loc) (D : Data) :
    newPostKP (GF := GF) γ P W Pk K b D = newPostKPM γ P W Pk K b D none := rfl

/-- **`newPostKPM`, by name** (as `newPostKP_named`, the counted stock kept folded: `rdStock`). -/
theorem newPostKPM_named (γ : BNames) (P : BParams) (W Pk K : BNames → IProp GF) (b : Loc)
    (D : Data) (t : Option Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) :
    newPostKPM (GF := GF) γ P W Pk K b D t Pr Hk ⊢
      iprop("#HnB" ∷ isBackendS γ P (W γ) (Pk γ) (Pk γ) iprop(True) b (Pr γ) (Hk γ) ∗
        "#HnSC" ∷ isStopChansM γ P (W γ) (Pk γ) b t (Pr γ) ∗
        "HnK" ∷ K γ ∗
        "HnV" ∷ bViewC γ 1 (vData P (D, ⟨∅, W64 0⟩)) true ∗ "HnH" ∷ plHook γ func.nil ∗
        "HnRB" ∷ rbOwn γ (rbData P D) ∗ "#HnPool" ∷ rdPool γ P b ∗ "HnRA" ∷ rdAuth γ P b ∗
        "HnRT" ∷ rdStock γ P b ∗
        "HnDl" ∷ dlInit γ ∗ "HnFk" ∷ fkCl γ P D ∗ "HnSr" ∷ srSlot γ b) := by
  unfold newPostKPM; exact .rfl

end poolLC

end backend
end EtcdGrove
end Perennial
