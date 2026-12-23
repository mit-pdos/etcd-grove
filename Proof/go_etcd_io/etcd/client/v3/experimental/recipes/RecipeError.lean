/- Comparing the sentinel ErrKeyExists with a real KV error. -/
module
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.InvRecipesClient
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Perennial.Proof.errors

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.recipes
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.experimental.recipes
open go_etcd_io.etcd.cache.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- ErrKeyExists is a pointer without an Is method. In particular a status
error's Is method can never see a status error as the target of this call.
The existing package facts therefore suffice without a description for it. -/
theorem wp_IsExists [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]
    (e k : GoInterfaceOk) (hk : errNewLeaf k) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.errors ∗ kvErr (GoInterface.ok e) }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #(GoInterface.ok e)))
        (Val #(GoInterface.ok k)))
    {{ (b : Bool), RET #b; ⌜b = false → e ≠ k⌝ }} := by
  iintro %Φ ⟨#Hinit, #Herr⟩ HΦ
  iunfold kvErr at Herr
  icases Herr with ⟨-, #Hse, -⟩
  iunfold statusErrOk at Hse
  icases Hse $$ %e %rfl with ⟨-, %hleaf, #Hg, -, %hty⟩
  have ht : _root_.Perennial.errors.TreeTyped (· = GoInterface.ok e) (GoInterface.ok k) := by
    intro ii tii hS ht heq
    cases hS
    cases ht
    obtain ⟨T, l, hT, -⟩ := hk.1
    exact hty.1.2.2 T (heq.trans hT)
  ihave #Htree : _root_.Perennial.errors.errorIsTree (GF := GF) (· = GoInterface.ok e)
      (fun _ => True) (GoInterface.ok k) $$ []
  · iintro !> %ii %h
    cases h
    obtain ⟨-, hU1, hU2⟩ := hleaf
    unfold _root_.Perennial.errors.errorWalkNode
    simp only [hU1, hU2, ↓reduceIte]
    isplitl
    · by_cases hIs : methodSet e.ty !! go!"Is" = some (go.Signature [go.error] false [go.bool])
      · simp only [hIs, ↓reduceIte]
        unfold grpcErrMethodsOk
        icases Hg with ⟨-, HIs⟩
        ihave ⟨%hety, -, %s0, %c0, %m0, -, #HIs'⟩ := HIs $$ %hIs
        iintro !> %Ψ - HΨ
        iapply HIs' $$ %(GoInterface.ok k) %m0 %Ψ []
        · iintro %tii %htt
          obtain ⟨h, ht'⟩ := htt
          cases h
          exact absurd (by rw [ht', ← hety]; exact hIs) hk.2.2
        inext
        iintro %b -
        iapply HΨ
        ipureintro; exact fun _ => trivial
      · simp only [hIs, ↓reduceIte]
        ipureintro; intro h; cases h
    · ipureintro; intro _ h; cases h
  wp_apply +noauto _root_.Perennial.errors.wp_Is_tree _ _ (GoInterface.ok e) (GoInterface.ok k)
    (fun tii h => by cases h; exact hk.1) ht $$ [$Hinit $Htree] as %b ⟨-, %Hmatch, -⟩
  · ipureintro; rfl
  iapply HΦ
  ipureintro
  intro hb heq
  subst e
  exact absurd (Hmatch k rfl hk.1 rfl) (by simp [hb])

end Perennial.EtcdGrove.recipes
end
