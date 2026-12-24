/-
`verifyEnv` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.verifyEnv
public import Spec.os.Environ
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
    (wp_Environ : os.Environ.spec (GF := GF) (hG := hG))
    (wp_SplitN : _root_.Perennial.strings.SplitN.spec (GF := GF) (hG := hG))
    (wp_HasPrefix : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Fatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG)) :
    flags.verifyEnv.spec (GF := GF) (hG := hG) := by
  intro _ _ _ lg pre used set mu ms
  have hE := @wp_Environ ‹_› ‹_› ‹_›
  generalize envList (Fs.fsEnviron (L := hG.goose_localGS)) = env at hE
  wp_start as ⟨#Hlg, Hu, Hs⟩
  ihave %hlg := zapLoggerOk_ne_null lg $$ Hlg
  wp_auto
  wp_apply hE as %sl ⟨Hsl, -, %hshort⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsl
  irename : (prefix_ptr ↦ pre : IProp GF) => Hpre
  ihave HI : ∃ (i : w64) (e0 : GoString),
      "i" ∷ i_ptr ↦ i ∗ "env" ∷ env_ptr ↦ e0 ∗ "lg" ∷ lg_ptr ↦ lg ∗ "Hpre" ∷ prefix_ptr ↦ pre ∗
      "usedEnvKey" ∷ usedEnvKey_ptr ↦ used ∗ "alreadySet" ∷ alreadySet_ptr ↦ set ∗
      "Hu" ∷ used ↦$ mu ∗ "Hs" ∷ set ↦$ ms ∗ "Hsl" ∷ sl ↦* env ∗ "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len⌝
    $$ [i env lg Hpre usedEnvKey alreadySet Hu Hs Hsl]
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
  wp_apply wp_SplitN x go!"=" (W64 2) (fun _ _ => by
    have := hshort x (List.mem_of_getElem? hx)
    simp only [maxAddr] at this
    omega) as %kv ⟨Hkv, -, -⟩
  obtain ⟨k0, kr, hkv⟩ := flags.splitN_cons x
  rw [show sint.Z (W64 2) = 2 from by decide, hkv]
  ihave %Hkl := ownSlice_len _ _ _ $$ Hkv
  have hkn : sint.nat kv.len = (sint.Z kv.len).toNat := rfl
  have hkl : 0 < (k0 :: kr).length := by simp
  have hz : sint.Z (W64 0) = 0 := by decide
  wp_join iprop(lg_ptr ↦ lg ∗ env_ptr ↦ x) with [lg env] as ⟨lg, env⟩
  · wp_if_destruct
    · iframe
    · wp_apply wp_String as %fd -
      wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [fd]
      isplitr
      · ipureintro; rfl
      iintro %lit -
      wp_auto
      wp_apply wp_Warn lg $$ []
      · iexact Hlg
      iframe
      ipureintro; rfl
  rw [ite_eq_left (by rw [hz]; omega)]
  wp_apply wp_load_slice_index kv (sint.Z (W64 0)) (k0 :: kr) _ k0 (by decide) $$ [Hkv] as Hkv
  · iframe Hkv
    ipureintro; rfl
  wp_apply (wp_map_lookup1 (K := GoString) (V := Bool) go.string go.bool used mu k0) $$ Hu as Hu
  have hnext : 0 ≤ sint.Z (i + W64 1) ∧ sint.Z (i + W64 1) ≤ sint.Z sl.len := by word
  rw [show zero_val Bool = false from rfl]
  generalize (mu !! k0).getD false = b
  cases b
  rotate_left
  · wp_auto
    wp_for_post
    iframe
    iexists _, _
    iframe
    ipureintro; exact hnext
  wp_auto
  rw [ite_eq_left (by rw [hz]; omega)]
  wp_apply wp_load_slice_index kv (sint.Z (W64 0)) (k0 :: kr) _ k0 (by decide) $$ [Hkv] as Hkv
  · iframe Hkv
    ipureintro; rfl
  wp_apply (wp_map_lookup1 (K := GoString) (V := Bool) go.string go.bool set ms k0) $$ Hs as Hs
  rw [show zero_val Bool = false from rfl]
  generalize (ms !! k0).getD false = b
  cases b
  rotate_left
  · wp_auto
    rw [decide_eq_false hlg]
    wp_auto
    rw [ite_eq_left (by rw [hz]; omega)]
    wp_apply wp_load_slice_index kv (sint.Z (W64 0)) (k0 :: kr) _ k0 (by decide) $$ [Hkv] as Hkv
    · iframe Hkv
      ipureintro; rfl
    wp_apply wp_String as %fd %hfd
    wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [fd]
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hfs, -⟩
    wp_auto
    wp_apply wp_Fatal lg $$ [Hfs] as %rv Hfalse
    · iframe Hlg
      zap_fields_ok Hfs
    iexfalso
    iexact Hfalse
  wp_auto
  wp_apply wp_HasPrefix
  wp_if_destruct
  · rw [decide_eq_false hlg]
    wp_auto
    wp_apply wp_String as %fd -
    wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [fd]
    isplitr
    · ipureintro; rfl
    iintro %lit -
    wp_auto
    wp_apply wp_Warn lg $$ []
    · iexact Hlg
    wp_for_post
    iframe
    iexists _, _
    iframe
    ipureintro; exact hnext
  · wp_for_post
    iframe
    iexists _, _
    iframe
    ipureintro; exact hnext

end proof

end EtcdGrove
end Perennial
