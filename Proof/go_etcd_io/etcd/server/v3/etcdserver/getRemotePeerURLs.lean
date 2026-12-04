/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/getRemotePeerURLs.lean` (#85 imb leg, 2026-12-04),
over the owned cluster's `Members()` with its clones' values and `sort.Strings`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.getRemotePeerURLs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MembersOwnedVals
public import Perennial.Spec.sort.Strings

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A range loop over a slice the loop only reads, whose body may `continue`** (`newestSnapshotEntry.lean`'s
`wp_slice_for_range_ro`, with a body returning `execute` or `continue`). -/
private theorem wp_slice_for_range_roc {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal ∨ bv = continueVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    have hj1 : j + 1 ≤ vs.length := hj
    rcases hbv with hbv | hbv <;> subst hbv
    · iapply wp_for_post_do
      wp_auto
      iframe
      iexists (j + 1)
      rw [hw]
      iframe
      ipureintro; exact hj1
    · iapply wp_for_post_continue
      wp_auto
      iframe
      iexists (j + 1)
      rw [hw]
      iframe
      ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

end loop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

attribute [-instance] pure_wp_slice_for_range in
theorem getRemotePeerURLs.wp_proof
    (hMembers : membership.RaftCluster.Members.specOwnedVals (GF := GF) (hG := hG))
    (hStrings : _root_.Perennial.sort.Strings.spec (GF := GF) (hG := hG)) :
    getRemotePeerURLs.spec (GF := GF) (hG := hG) := by
  intro cl name q ms mem Hsz Hbound
  wp_start as ⟨Hmu, Hmem⟩
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.sort $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_slice_make2 (V := GoString) (W64 0) $$ [] as %us0 ⟨Hus0, Hcap0⟩
  · ipureintro; decide
  wp_apply (hMembers cl q ms mem Hsz) $$ [Hmu Hmem] as %sl ⟨Hmu, Hmem, %l, Hsl, Hcl, %Hvals⟩
  · iframe #; iframe
  wp_apply (wp_slice_for_range_roc _ sl (l.map Prod.fst) (DFrac.own 1) _
    (fun j => iprop(∃ (usl : GoSlice) (acc : List GoString) (x : Loc),
      us_ptr ↦ usl ∗ usl ↦* acc ∗ ownSliceCap GoString usl (DFrac.own 1) ∗ m_ptr ↦ x ∗
      local_ptr ↦ name ∗ ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      ⌜acc = remotePeerURLsOf ((l.take j).map Prod.snd) name⌝))) $$ Hsl [us Hus0 Hcap0 m «local» Hcl]
  · iexists us0, [], _
    iframe
    ipureintro; simp [remotePeerURLsOf_nil]
  · imodintro
    iintro %j %x %hx ⟨%usl, %acc, %x0, us, Hus, Hcap, m, «local», Hcl, %Hacc⟩ Hsl
    rw [List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    icases membership.membersV_acc l j p hp $$ Hcl with ⟨Hp, Hclose⟩
    iunfold membership.memberOwnV at Hp
    icases Hp with ⟨%Hpnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
    have htake : (l.take (j + 1)).map Prod.snd = (l.take j).map Prod.snd ++ [p.2] := by
      rw [List.take_add_one, hp]; simp
    wp_auto
    by_cases hn : p.2.name = name
    · rw [decide_eq_true hn]
      wp_auto
      iframe Hsl
      isplitr
      · ipureintro; right; rfl
      iexists usl, acc, p.1
      iframe us Hus Hcap m «local»
      isplitl [Hclose Hid Hpu Hil Hnm Hcu Hpus Hcus]
      · iapply Hclose
        iunfold membership.memberOwnV
        isplitr
        · ipureintro; exact Hpnn
        iexists pu, cu
        iframe
      ipureintro
      rw [htake, remotePeerURLsOf_snoc, Hacc]; simp [hn]
    · rw [decide_eq_false hn]
      wp_auto
      wp_apply wp_slice_append (V := GoString) usl acc pu p.2.peerURLs (DFrac.own 1)
        $$ [$Hus $Hcap $Hpus] as %usl' ⟨Hus, Hcap, Hpus⟩
      iframe Hsl
      isplitr
      · ipureintro; left; rfl
      iexists usl', acc ++ p.2.peerURLs, p.1
      iframe us Hus Hcap m «local»
      isplitl [Hclose Hid Hpu Hil Hnm Hcu Hpus Hcus]
      · iapply Hclose
        iunfold membership.memberOwnV
        isplitr
        · ipureintro; exact Hpnn
        iexists pu, cu
        iframe
      ipureintro
      rw [htake, remotePeerURLsOf_snoc, Hacc]; simp [hn]
  iintro ⟨%usl, %acc, %x, us, Hus, Hcap, m, «local», Hcl, %Hacc⟩ Hsl
  rw [List.length_map, List.take_length] at Hacc
  wp_auto
  wp_apply (hStrings usl acc) $$ [Hus] as %acc' ⟨Hus, %Hperm, %Hsorted⟩
  · iframe #; iframe Hus
    ipureintro; rw [Hacc]; exact Hbound _ Hvals
  iapply HΦ
  iframe Hmu Hmem
  iexists l.map Prod.snd, acc'
  iframe Hus
  ipureintro
  refine ⟨Hvals, ?_, Hsorted⟩
  rw [← Hacc]; exact Hperm.symm

end proof

end EtcdGrove
end Perennial

end
