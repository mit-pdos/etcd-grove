/-
Lean-first (no Rocq counterpart).

The proof of `hashState`: two nested `for range` loops (`wp_map_for_range`), the inner one over a
bucket map read-only; nothing is claimed of the hash.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.hashState
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.hashString

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem hashState.wp_proof (wp_hashString : hashString.spec (GF := GF) (hG := hG)) :
    hashState.spec (GF := GF) (hG := hG) := by
  intro l D dq
  wp_start as Hst
  unfold stateOwn
  icases Hst with ⟨%M, Hm, %Hdom, #Hbk⟩
  try wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (fun (_ : List GoString) (_ : Int) => iprop(∃ (x : GoString) (y : GoMap)
      (hv : w64), "n" ∷ n_ptr ↦ x ∗ "b" ∷ b_ptr ↦ y ∗ "h" ∷ h_ptr ↦ hv)) $$ Hm
  iintro %keys _
  isplitl [n b h]
  · iexists _, _, _
    iframe
  isplitr
  · imodintro
    iintro %i %key %ml ⟨_, %Hml⟩ HP
    iNamed HP
    try wp_auto
    wp_apply wp_hashString
    try wp_auto
    ihave Hx := Hbk $$ %key %ml %Hml
    icases Hx with ⟨%bk, -, #Hml⟩
    wp_func_lits
    wp_bind (App (App (Val (map.forRange _ _)) _) _)
    iapply wp_map_for_range (fun (_ : List GoString) (_ : Int) => iprop(∃ (x y : GoString)
        (hv : w64), "k" ∷ k_ptr ↦ x ∗ "v" ∷ v_ptr ↦ y ∗ "hb" ∷ hb_ptr ↦ hv)) $$ Hml
    iintro %keys' _
    isplitl [k v hb]
    · iexists _, _, _
      iframe
    isplitr
    · imodintro
      iintro %j %k' %v' _ HP
      iNamed HP
      try wp_auto
      wp_apply wp_hashString
      wp_apply wp_hashString
      try wp_auto
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      iexists _, _, _
      iframe
    iintro HP -
    iNamed HP
    try wp_auto
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists _, _, _
    iframe
  iintro HP Hm
  iNamed HP
  try wp_auto
  iapply HΦ
  iexists M
  iframe
  isplitr
  · ipureintro; exact Hdom
  iexact Hbk

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
