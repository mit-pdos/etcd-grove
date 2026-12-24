/- Lean-first (no Rocq counterpart); #102 item 13, 2026-12-24.

The proof of `stmKey`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmKey
public import Spec.strconv.Itoa

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode internal.strconv
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem stmKey.wp_proof (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG)) :
    stmKey.spec (GF := GF) (hG := hG) := by
  intro i hi
  wp_start
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Itoa as %s %Hs
  have he : stmKeyOf (sint.nat i) = stmPfx ++ s := by
    rw [Hs, stmKeyOf, show W64 ((sint.nat i : Nat) : Int) = i by word]
  rw [he]
  iapply HΦ
  itrivial

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
