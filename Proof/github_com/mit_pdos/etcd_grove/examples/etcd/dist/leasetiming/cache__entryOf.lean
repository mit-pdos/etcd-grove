/-
Lean-first (no Rocq counterpart).

The proof of `(*cache).entryOf`: a map lookup, and on a miss a new zero `entry` inserted.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__entryOf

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

theorem cache.entryOf.wp_proof : cache.entryOf.spec (GF := GF) (hG := hG) := by
  intro c mref ents key
  wp_start as ⟨#Hents, Hm⟩
  wp_auto
  wp_apply wp_map_lookup2 $$ Hm as Hm
  cases hk : ents !! key with
  | some e =>
    simp only [Option.isSome_some, decide_true, Bool.not_true, Option.getD_some]
    wp_auto
    iapply HΦ
    ileft
    iframe Hm
    ipureintro
    rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, decide_false, Bool.not_false, Option.getD_none]
    wp_auto
    wp_apply wp_mapInsert $$ Hm as Hm
    iapply HΦ
    iright
    iframe

end proof

end leasetiming
end EtcdGrove
end Perennial
