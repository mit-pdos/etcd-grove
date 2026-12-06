/-
Lean-first (no Rocq counterpart).

The proof of `failOf`: `err` against `rpctypes`' three refusals (`EtcdError` values, comparable),
each known from `rpctypes`' initialization.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.failOf
public import Proof.errors.EtcdErrorCmp

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem failOf.wp_proof : failOf.spec (GF := GF) (hG := hG) := by
  intro err htyped
  wp_start
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hrpc
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%xK, #HK, %HdK⟩, ⟨%xD, #HD, %HdD⟩, ⟨%xT, #HT, %HdT⟩, -⟩
  wp_auto
  cases err with
  | nil =>
    simp only [interface.mkOk]
    wp_auto
    iapply HΦ
    iright; iright; iright
    iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ok ii =>
    haveI := etcdError_checkComparable (GF := GF) (hlc := hlc)
    haveI := fun x y => etcdError_eq_pureWp (GF := GF) (hlc := hlc) x y
    simp only [interface.mkOk]
    by_cases hty : ii.ty = go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty
    · obtain ⟨x, hx⟩ := htyped ii rfl hty
      obtain ⟨ity, iv⟩ := ii
      simp only at hty hx
      subst hty hx
      simp only [↓reduceIte]
      wp_auto
      wp_if_destruct
      · iapply HΦ
        ileft
        isplit
        · iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · subst Hif; iexact HK
      · (try simp only [interface.mkOk, ↓reduceIte])
        (try wp_auto)
        wp_if_destruct
        · iapply HΦ
          iright; ileft
          isplit
          · iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · subst Hif; iexact HD
        · (try simp only [interface.mkOk, ↓reduceIte])
          (try wp_auto)
          wp_if_destruct
          · iapply HΦ
            iright; iright; ileft
            isplit
            · iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · subst Hif; iexact HT
          · iapply HΦ
            iright; iright; iright
            iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hty, ↓reduceIte]
      wp_auto
      simp only [hty, ↓reduceIte]
      wp_auto
      simp only [hty, ↓reduceIte]
      wp_auto
      iapply HΦ
      iright; iright; iright
      iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
