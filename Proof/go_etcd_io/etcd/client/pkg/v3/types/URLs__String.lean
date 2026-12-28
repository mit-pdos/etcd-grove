/-
The proof of `types.URLs.String` (`Spec/go_etcd_io/etcd/client/pkg/v3/types/URLs__String.lean`), over `StringSlice`. `strings.Join` of at most one text returns
it and joins nothing, so the bound of Perennial's spec for `Join` is not needed: the proof runs `Join`'s first two cases.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__String
public import Perennial.Spec.strings.Join

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `strings.Join` of at most one string returns, whatever its length. -/
theorem strings.Join.wp_proofShort [_root_.Perennial.strings.Assumptions] (elems : GoSlice) (xs : List GoString) (sep : GoString) (h : xs.length ≤ 1) :
    {{ (elems ↦* xs : IProp GF) }}
      (App (App (Val (@! _root_.Perennial.strings.Join)) (Val #elems)) (Val #sep))
    {{ (s : GoString), RET #s; True }} := by
  iintro %Φ Hs HΦ
  wp_func_call
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  match xs, h, Hlen with
  | [], _, Hlen =>
    have : sint.Z elems.len = 0 := by have := Hlen.1; simp only [List.length_nil] at this; word
    wp_if_destruct
    · iapply HΦ; itrivial
    · exfalso; word
  | [x], _, Hlen =>
    have : sint.Z elems.len = 1 := by have := Hlen.1; simp only [List.length_singleton] at this; word
    wp_if_destruct
    · exfalso; word
    wp_if_destruct
    · rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index elems (sint.Z (W64 0)) [x] (DFrac.own 1) x (by decide) $$ [Hs] as Hs
      · iframe; ipureintro; rfl
      iapply HΦ; itrivial
    · exfalso; word

variable [package_sem : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

theorem types.URLs.String.wp_proof (wp_StringSlice : types.URLs.StringSlice.specP (GF := GF) (hG := hG)) :
    types.URLs.String.law (GF := GF) (hG := hG) := by
  intro sl us hus hplain
  wp_start as #Hsl
  wp_auto
  wp_apply wp_StringSlice sl us hplain $$ [] as %out ⟨Hout, -⟩
  · iframe #
  try wp_auto
  wp_apply strings.Join.wp_proofShort out _ go!"," (by rw [List.length_map]; exact hus) $$ Hout as %s -
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
