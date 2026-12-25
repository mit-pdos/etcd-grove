/-
Proof of `Spec/go_etcd_io/etcd/client/pkg/v3/types/URLsMap__StringNil.lean`. (p2-su-start, 2026-12-25) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__StringNil
public import Perennial.Spec.sort.Strings
public import Perennial.Spec.strings.Join
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__String

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

theorem types.URLsMap.String.wp_proofNil
    (hSort : sort.Strings.spec (GF := GF) (hG := hG)) (hJoin : strings.Join.spec (GF := GF) (hG := hG)) :
    types.URLsMap.String.specNil (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_wand (Φ := fun w => iprop(⌜w = executeVal⌝)) $$ []
  · iintro
    wp_call
    ipureintro; rfl
  iintro %w %hw
  subst hw
  wp_auto
  ihave #Hsortp : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  ihave #Hstrp : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave Hps : (slice.nil ↦* ([] : List GoString) : IProp GF) $$ []
  · iapply ownSlice_nil
  wp_apply hSort slice.nil [] $$ [Hps] as %xs' ⟨Hps, %Hperm, -⟩
  · iframe #; iframe; ipureintro; decide
  obtain rfl : xs' = [] := by simpa using Hperm.symm.eq_nil
  try wp_auto
  wp_apply hJoin slice.nil [] (DFrac.own 1) go!"," $$ [Hps] as -
  · iframe #; iframe; ipureintro; decide
  rw [show (go!"," : GoString).intercalate ([] : List GoString) = [] from rfl]
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
