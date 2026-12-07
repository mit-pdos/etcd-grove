/-
Lean-first (no Rocq counterpart).

The proof of `put`: `lookup`, then `setKey` with the new version and create revision.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.put
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.lookup
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.setKey

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem put.wp_proof (wp_lookup : lookup.spec (GF := GF) (hG := hG))
    (wp_setKey : setKey.spec (GF := GF) (hG := hG)) : put.spec (GF := GF) (hG := hG) := by
  intro sl es dq r k v
  wp_start as ⟨Hs, %Hsort, %Hb⟩
  wp_auto
  wp_apply wp_lookup sl es dq k $$ [$Hs] as %old %ok ⟨Hs, %Hlk⟩
  · ipureintro; exact Hsort
  have hr : lookupL es k = (old, ok) := Hlk.symm
  cases ok
  · wp_auto
    wp_apply wp_setKey sl es dq k ⟨v, r, W64 1, r⟩ $$ [$Hs] as %out ⟨Hs, Ho, Hocap⟩
    · ipureintro; exact ⟨Hsort, Hb⟩
    iapply HΦ
    rw [show putL es r k v = setKeyL es k ⟨v, r, W64 1, r⟩ by simp [putL, hr]]
    iframe
  · wp_auto
    wp_apply wp_setKey sl es dq k ⟨v, r, old.Ver' + W64 1, old.Create'⟩ $$ [$Hs] as %out ⟨Hs, Ho, Hocap⟩
    · ipureintro; exact ⟨Hsort, Hb⟩
    iapply HΦ
    rw [show putL es r k v = setKeyL es k ⟨v, r, old.Ver' + W64 1, old.Create'⟩ by simp [putL, hr]]
    iframe

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
