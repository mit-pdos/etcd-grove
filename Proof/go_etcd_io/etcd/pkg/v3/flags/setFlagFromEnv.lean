/-
`setFlagFromEnv` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.setFlagFromEnv
public import Spec.go_etcd_io.etcd.pkg.v3.flags.FlagToEnv
public import Spec.os.Getenv

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.Assumptions]

theorem flags.setFlagFromEnv.wp_proof
    (wp_FlagToEnv : flags.FlagToEnv.spec (GF := GF) (hG := hG))
    (wp_Getenv : os.Getenv.spec (GF := GF) (hG := hG)) :
    flags.setFlagFromEnv.spec (GF := GF) (hG := hG) := by
  intro _ _ _ lg fs pre fname used set m log hn henv
  wp_start as Hset
  wp_auto
  wp_apply wp_FlagToEnv pre fname hn
  wp_apply (wp_map_lookup1 (K := GoString) (V := Bool) go.string go.bool set m _) $$ Hset as Hset
  rw [show zero_val Bool = false from rfl]
  generalize (m !! flags.envName pre fname).getD false = b at henv
  cases b
  · simp only [Bool.not_false]
    wp_auto
    wp_apply wp_Getenv
    rw [henv rfl]
    wp_auto
    iapply HΦ
    iexact Hset
  · simp only [Bool.not_true]
    wp_auto
    iapply HΦ
    iexact Hset

end proof

end EtcdGrove
end Perennial
