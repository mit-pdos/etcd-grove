/-
Lean-first (no Rocq counterpart).

The proof of `guaranteed`: the range check, then `(*Time).Add` (`time.Time.wp_ptr_Add_of`, from `Time.Add`'s spec).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.guaranteed
public import Perennial.Proof.time.PtrMethods

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [time_sem : time.Assumptions]

theorem guaranteed.wp_proof (wp_Add : time.Time.Add.spec (GF := GF) (hG := hG)) :
    guaranteed.spec (GF := GF) (hG := hG) := by
  intro t0 ttl
  wp_start
  wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro
    refine ⟨⟨(fun h => nomatch h), (fun h => ?_)⟩, fun _ => rfl⟩
    have : sint.Z (W64 0) = 0 := by decide
    omega
  wp_if_destruct
  · iapply HΦ
    ipureintro
    refine ⟨⟨(fun h => nomatch h), (fun h => ?_)⟩, fun _ => rfl⟩
    have : sint.Z (W64 9000000000) = 9000000000 := by decide
    omega
  wp_apply time.Time.wp_ptr_Add_of wp_Add $$ [$t0] as %d t0
  iapply HΦ
  ipureintro
  refine ⟨⟨(fun _ => ⟨?_, ?_⟩), (fun _ => rfl)⟩, (fun h => nomatch h)⟩
  · have : sint.Z (W64 0) = 0 := by decide
    omega
  · have : sint.Z (W64 9000000000) = 9000000000 := by decide
    omega

end proof

end leasetiming
end EtcdGrove
end Perennial
