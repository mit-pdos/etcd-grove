/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/clusterInfo__add.lean`. Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__add
public import Spec.sort.Sort
public import Spec.strings.ContainsRune
public import Perennial.Spec.strings.HasPrefix
public import Perennial.Spec.errors.New
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.getMemberKeyPrefix
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__Len
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__Less
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__Swap
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__exist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]

theorem clusterInfo.add.wp_proof (wp_Sort : EtcdGrove.sort.«Sort».spec (GF := GF) (hG := hG))
    (wp_ContainsRune : EtcdGrove.strings.ContainsRune.spec (GF := GF) (hG := hG))
    (wp_HasPrefix : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (wp_New : _root_.Perennial.errors.New.spec (GF := GF) (hG := hG))
    (wp_pfx : getMemberKeyPrefix.spec (GF := GF) (hG := hG))
    (wp_Len : clusterInfo.Len.spec (GF := GF) (hG := hG))
    (wp_Less : clusterInfo.Less.spec (GF := GF) (hG := hG))
    (wp_Swap : clusterInfo.Swap.spec (GF := GF) (hG := hG))
    (wp_exist : clusterInfo.exist.spec (GF := GF) (hG := hG)) :
    clusterInfo.add.spec (GF := GF) (hG := hG) := by
  intro l tok ms m htok hval hms
  wp_start as Hc
  iunfold ownCls at Hc
  icases Hc with ⟨%sl, Htok, Hms, Hsl, Hcap⟩
  ihave %Hl := ownSlice_len $$ Hsl
  wp_auto
  wp_apply wp_pfx tok htok
  try wp_auto
  wp_apply wp_HasPrefix
  try wp_auto
  by_cases hp : memberPfx tok <+: m.peerRegKey'
  case neg =>
    simp only [hp, _root_.decide_false, Bool.not_false, ↓reduceIte]
    try wp_auto
    wp_apply wp_New as %e ⟨-, #He⟩
    try wp_auto
    iapply HΦ
    iright
    isplitr
    · ipureintro; exact ⟨by simp, fun h => hp h.1⟩
    isplitr
    · iunfold errSays; iexists e, _
      isplitr
      · ipureintro; rfl
      iexact He
    iunfold ownCls
    iexists sl
    iframe
  simp only [hp, _root_.decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  try wp_auto
  wp_apply wp_ContainsRune _ _ hval
  try wp_auto
  by_cases hq : 0 ≤ _root_.Perennial.strings.indexRune m.peerURLsMap' (W32 61)
  case neg =>
    simp only [hq, _root_.decide_false, Bool.not_false, ↓reduceIte]
    try wp_auto
    wp_apply wp_New as %e ⟨-, #He⟩
    try wp_auto
    iapply HΦ
    iright
    isplitr
    · ipureintro; exact ⟨by simp, fun h => hq h.2.1⟩
    isplitr
    · iunfold errSays; iexists e, _
      isplitr
      · ipureintro; rfl
      iexact He
    iunfold ownCls
    iexists sl
    iframe
  simp only [hq, _root_.decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  try wp_auto
  wp_apply wp_exist l tok ms $$ [Htok Hms Hsl Hcap] as Hc
  · iunfold ownCls; iexists sl; iframe
  try wp_auto
  by_cases hk : m.peerRegKey' ∈ ms.map (·.peerRegKey')
  case pos =>
    simp only [hk, _root_.decide_true, ↓reduceIte]
    try wp_auto
    wp_apply wp_New as %e ⟨-, #He⟩
    try wp_auto
    iapply HΦ
    iright
    iframe Hc
    isplitr
    · ipureintro; exact ⟨by simp, fun h => h.2.2 hk⟩
    iunfold errSays; iexists e, _
    isplitr
    · ipureintro; rfl
    iexact He
  simp only [hk, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
  iunfold ownCls at Hc
  clear Hl
  icases Hc with ⟨%sl, Htok, Hms, Hsl, Hcap⟩
  ihave %Hl := ownSlice_len $$ Hsl
  try wp_auto
  wp_apply wp_slice_literal (V := memberInfo) (l := [m])
  isplitr
  · ipureintro; rfl
  iintro %l1 ⟨Hl1, -⟩
  try wp_auto
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hl1] as %sl' ⟨Hsl, Hcap, -⟩
  try wp_auto
  wp_apply wp_Sort memberInfo ⟨go.GoType.PointerType clusterInfo.ty, #l⟩ (ownCls l tok) memLt (ms ++ [m]) memLt_swo
    $$ [Htok Hms Hsl Hcap] as %ms' ⟨Hc, %Hp, %Hs⟩
  · isplitr
    · iunfold sorterSpec
      isplitr
      · iintro !> %L !> %Ψ HL HΨ
        wp_apply wp_Len l tok L $$ [$HL] as ⟨HL, -⟩
        iapply HΨ $$ HL
      isplitr
      · iintro !> %L %i %j %a %b %Hij !> %Ψ HL HΨ
        wp_apply wp_Less l tok L i j a b Hij.1 Hij.2.1 Hij.2.2.1 Hij.2.2.2 $$ [$HL] as HL
        iapply HΨ $$ HL
      · iintro !> %L %i %j %a %b %Hij !> %Ψ HL HΨ
        wp_apply wp_Swap l tok L i j a b Hij.1 Hij.2.1 Hij.2.2.1 Hij.2.2.2 $$ [$HL] as HL
        iapply HΨ $$ HL
    isplitl
    · iunfold ownCls; iexists sl'; iframe
    ipureintro; have := hms ⟨hp, hq, hk⟩; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  try wp_auto
  iapply HΦ
  ileft
  isplitr
  · ipureintro; exact ⟨rfl, hp, hq, hk⟩
  iexists ms'
  iframe Hc
  ipureintro
  refine ⟨Hp, List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_⟩
  have := Hs i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
  simp only [memLt, decide_eq_false_iff_not] at this
  omega
end proof

end v3discovery
end EtcdGrove
end Perennial
