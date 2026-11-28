/-
Package initialization of `crypto.x509`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. Its initializer allocates `dnsCompareTable` and `certDirectories`, stores
`certDirectories`' literal and runs its two translated `init`s (pr-nocrash etcd#22807; types only
otherwise, its other variables goose `[[skip]]`s): `constraints.go`'s stores the lowercase of every byte
in `dnsCompareTable` (a loop over its 256 entries), `root_linux.go`'s does nothing (`goos.IsAndroid` is 0).
-/
module

public import Proof.crypto.x509.PkgInit
public import Proof.runtime.PkgInitExt

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.crypto.x509.Assumptions]

namespace crypto.x509

theorem wp_initialize'_lb (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.crypto.x509 get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.crypto.x509 }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoSlice) certDirectories _ as HcertDirectories
  wp_apply wp_GlobalAlloc (V := GoArray w8 256) dnsCompareTable _ as HdnsCompareTable
  -- translated initializer of certDirectories))
  try wp_auto
  wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %scd ⟨-, -⟩
  try wp_auto
  -- the translated init.«0»
  wp_func_call
  wp_call
  try wp_auto
  ihave IH : iprop(∃ (j : w64) (a : GoArray w8 256), "i" ∷ i_ptr ↦ j ∗ "T" ∷ globalAddr dnsCompareTable ↦ a ∗ "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ 256⌝) $$ [i HdnsCompareTable]
  · iexists _, _; iframe; ipureintro; exact ⟨by word, by word⟩
  wp_for IH
  wp_if_destruct
  · try simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
    have hj0 : 0 ≤ sint.Z j := Hj.1
    have hj1 : sint.Z j < 256 := by word
    obtain ⟨vs⟩ := a
    icases persistent_entails_left (array_len _ _ _ _) $$ T with ⟨T, %Hvlen⟩
    obtain ⟨d, hd⟩ : ∃ d, vs[(sint.Z j).toNat]? = some d :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    try wp_auto
    wp_if_destruct <;> (try wp_auto)
    all_goals (try (wp_if_destruct <;> (try wp_auto)))
    all_goals
      try rw [ite_eq_left ⟨hj0, hj1⟩]
      icases array_acc (V := w8) _ (sint.Z j) _ 256 (array.mk 256 vs) d hj0 hd $$ T with ⟨Hel, Hclose⟩
      try wp_auto
      ihave T := Hclose $$ %_ Hel
      wp_for_post
      iframe
      iexists j + W64 1, _
      iframe
      ipureintro
      exact ⟨by word, by word⟩
  -- the loop exit, then the store of 0 at index 46 (the period)
  try wp_auto
  obtain ⟨vs⟩ := a
  icases persistent_entails_left (array_len _ _ _ _) $$ T with ⟨T, %Hvlen⟩
  obtain ⟨d, hd⟩ : ∃ d, vs[(sint.Z (W64 46)).toNat]? = some d :=
    ⟨_, List.getElem?_eq_getElem (by rw [show sint.Z (W64 46) = 46 by word]; omega)⟩
  icases array_acc (V := w8) _ (sint.Z (W64 46)) _ 256 (array.mk 256 vs) d (by decide) hd $$ T
    with ⟨Hel, Hclose⟩
  try wp_auto
  ihave T := Hclose $$ %_ Hel
  try wp_auto
  -- the translated init.«1»
  wp_func_call
  wp_call
  try wp_auto
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.crypto.x509 get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.crypto.x509 }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end crypto.x509

end init

end Perennial
