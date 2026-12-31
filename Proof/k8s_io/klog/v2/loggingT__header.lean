/-
Proof of `Spec/k8s_io/klog/v2/loggingT__header.lean`, over the translated body (2026-12-28).
-/
module

public import Spec.k8s_io.klog.v2.loggingT__header
public import Spec.k8s_io.klog.v2.loggingT__formatHeader
public import Spec.time.NowLoc
public import Perennial.Proof.runtime.Link
public import Perennial.Proof.strings.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

/-- `LastIndex`'s result is within the string. -/
theorem klog.lastIndex_bound (s sep : GoString) :
    -1 ≤ strings.lastIndex s sep ∧ strings.lastIndex s sep ≤ s.length := by
  have h : ∀ n : Nat, -1 ≤ strings.lastIndexFrom s sep n ∧ strings.lastIndexFrom s sep n ≤ n := by
    intro n
    induction n with
    | zero => unfold strings.lastIndexFrom; split <;> omega
    | succ n ih => unfold strings.lastIndexFrom; split <;> omega
  exact h s.length

/-- A byte `LastIndex` finds is within the string: the slice after it is in range. -/
theorem klog.lastIndex_lt (s : GoString) (c : w8) (h : 0 ≤ strings.lastIndex s [c]) :
    strings.lastIndex s [c] + 1 ≤ s.length := by
  have hp : ∀ n : Nat, 0 ≤ strings.lastIndexFrom s [c] n → [c] <+: s.drop (strings.lastIndexFrom s [c] n).toNat := by
    intro n
    induction n with
    | zero =>
      unfold strings.lastIndexFrom; split
      · rename_i h; intro _; simpa using h
      · intro h; omega
    | succ n ih =>
      unfold strings.lastIndexFrom; split
      · rename_i h; intro _; simpa using h
      · exact ih
  have h1 := (klog.lastIndex_bound s [c]).2
  have h2 := (hp s.length h).length_le
  change 0 ≤ strings.lastIndexFrom s [c] s.length at h
  change strings.lastIndexFrom s [c] s.length ≤ s.length at h1
  change strings.lastIndexFrom s [c] s.length + 1 ≤ s.length
  rw [List.length_drop] at h2
  simp only [List.length_cons, List.length_nil] at h2
  omega

theorem klog.loggingT.header.wp_proof
    (wp_formatHeader : klog.loggingT.formatHeader.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.specLoc (GF := GF) (hG := hG)) :
    klog.loggingT.header.spec (GF := GF) (hG := hG) := by
  intro s depth hs
  wp_start
  ihave #Hk : (k8s_io.apiserver.pkg.storage.etcd3.klogInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold k8s_io.apiserver.pkg.storage.etcd3.klogInit at Hk
  icases Hk with ⟨-, -, #Hlogger, -, #Hfilter, #Hskip, #Hadd, #Hstd, #Hleg, #Htl, #Hnow, -⟩
  try wp_auto
  wp_apply runtime.wp_Caller as %pc %file %line %ok -
  try wp_auto
  have key := klog.lastIndex_bound file go!"/"
  rcases ok with _ | _
  · try wp_auto
    wp_apply wp_Now as %t ⟨%loc, #Hloc, %hloc⟩
    try wp_auto
    wp_apply wp_formatHeader s _ _ t loc hs hloc $$ [$Hloc] as %b %h ⟨%hne, Hb⟩
    try wp_auto
    iapply HΦ
    iframe Hb
    ipureintro; exact hne
  · try wp_auto
    wp_apply strings.wp_LastIndex
    try wp_auto
    wp_if_destruct
    · -- the file name after the last `/`
      try wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %hfl
      have hsl : sint.Z (W64 (strings.lastIndex file go!"/")) = strings.lastIndex file go!"/" := by word
      have hlt := klog.lastIndex_lt file (W8 47) (hsl ▸ Hif)
      try wp_auto
      rw [ite_eq_left (by refine ⟨?_, ?_, ?_⟩ <;> word)]
      try wp_auto
      wp_apply wp_Now as %t ⟨%loc, #Hloc, %hloc⟩
      try wp_auto
      wp_apply wp_formatHeader s _ _ t loc hs hloc $$ [$Hloc] as %b %h ⟨%hne, Hb⟩
      try wp_auto
      iapply HΦ
      iframe Hb
      ipureintro; exact hne
    · try wp_auto
      wp_apply wp_Now as %t ⟨%loc, #Hloc, %hloc⟩
      try wp_auto
      wp_apply wp_formatHeader s _ _ t loc hs hloc $$ [$Hloc] as %b %h ⟨%hne, Hb⟩
      try wp_auto
      iapply HΦ
      iframe Hb
      ipureintro; exact hne

end proof

end EtcdGrove
end Perennial
