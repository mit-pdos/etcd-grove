/-
`verifyEnv` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.verifyEnv
public import Perennial.Spec.strings.SplitN
public import Perennial.Spec.strings.HasPrefix
public import Proof.go_etcd_io.etcd.pkg.v3.flags.EnvLemmas
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.String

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

theorem flags.verifyEnv.wp_proof
    (wp_SplitN : _root_.Perennial.strings.SplitN.spec (GF := GF) (hG := hG))
    (wp_HasPrefix : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Fatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG)) :
    flags.verifyEnv.spec (GF := GF) (hG := hG) := by
  intro env lg pre used set mu ms ⟨hshort, wp_Environ⟩
  wp_start as ⟨#Hlg, Hu, Hs⟩
  ihave %hlg := zapLoggerOk_ne_null lg $$ Hlg
  wp_auto
  wp_apply wp_Environ as %sl Hsl
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsl
  trace_state
  ihave HI : ∃ (i : w64) (e0 : GoString),
      "i" ∷ i_ptr ↦ i ∗ "env" ∷ env_ptr ↦ e0 ∗ "lg" ∷ lg_ptr ↦ lg ∗ "prefix" ∷ prefix_ptr ↦ pre ∗
      "usedEnvKey" ∷ usedEnvKey_ptr ↦ used ∗ "alreadySet" ∷ alreadySet_ptr ↦ set ∗
      "Hu" ∷ used ↦$ mu ∗ "Hs" ∷ set ↦$ ms ∗ "Hsl" ∷ sl ↦* env ∗ "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len⌝
    $$ [i env lg «prefix» usedEnvKey alreadySet Hu Hs Hsl]
  · iexists (W64 0), _
    iframe
    ipureintro
    exact ⟨by decide, Hsl.2⟩
  wp_for HI
  have hn : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
  have hni : sint.nat i = (sint.Z i).toNat := rfl
  wp_if_destruct
  rotate_left
  · iapply HΦ
    iframe
  obtain ⟨x, hx⟩ : ∃ x, env[sint.nat i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [ite_eq_left (by omega)]
  wp_apply wp_load_slice_index sl (sint.Z i) env _ x (by omega) $$ [Hsl] as Hsl
  · iframe Hsl
    ipureintro; exact hx
  wp_apply wp_SplitN x go!"=" (W64 2) (fun _ _ => hshort x (List.mem_of_getElem? hx)) as %kv ⟨Hkv, -, -⟩
  obtain ⟨k0, kr, hkv⟩ := flags.splitN_cons x
  rw [show sint.Z (W64 2) = 2 from by decide, hkv]
  ihave %Hkl := ownSlice_len _ _ _ $$ Hkv
  trace_state

end proof

end EtcdGrove
end Perennial
