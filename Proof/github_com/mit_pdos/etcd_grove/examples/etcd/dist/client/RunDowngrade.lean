/- `RunDowngrade` (#102 item 10): one client for each member, as RunMoveLeader (whose proof this one's first loop
follows); then rounds at a random member, whose refused versions are the pinned etcd's (`srvDgAllowed_36`,
`srvDgAllowed_38`). Lean-first (no Rocq counterpart). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunDowngrade
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintJoin
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.MembersDefs
public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Spec.strconv.Itoa
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist EtcdPb etcdstart

attribute [-instance] pure_wp_slice_for_range

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 4800000 in
theorem RunDowngrade.wp_proof
    (Member : GoString → IProp GF) [∀ ep, Persistent (Member ep)]
    (Ready : Loc → GoString → IProp GF) [∀ cl ep, Persistent (Ready cl ep)]
    (ready : ∀ cl ep, isMaintenanceClient cl ep ∗ Member ep ⊢ Ready cl ep)
    (wp_new : newClient.maintSpec (GF := GF) (hG := hG))
    (wp_pick : pickInt.spec (GF := GF) (hG := hG))
    (wp_dgReq : dgReq.spec Ready)
    (wp_dgRefused : dgRefused.spec Ready)
    (wp_dgNotEnabled : dgNotEnabled.spec Ready)
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG)) :
    RunDowngrade.spec Member := by
  intro eps addrs rounds hV Htb hne Hok
  wp_start as ⟨Hlt, #Heps, #Hmembers⟩
  ihave %Hlen := ownSlice_len $$ Heps
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (wp_slice_make2 (V := Loc) eps.len) as %clsl ⟨Hclsl, -⟩
  · ipureintro; word
  (try wp_auto)
  unfold slice.forRange
  (try wp_auto)
  rename_i ix_ptr
  irename : (ix_ptr ↦ zero_val w64 : IProp GF) => ix
  have hkn : sint.nat eps.len = addrs.length := by word

  -- The initialized prefix has one Ready fact per endpoint. Its deferred
  -- cleanup is usable even if the next constructor fails.
  ihave HI : (∃ (j : Nat) (iv : w64) (ev : GoString) (cs : List Loc) (dv : GoFunc),
      "i" ∷ i_ptr ↦ W64 j ∗ "ix" ∷ ix_ptr ↦ iv ∗ "ep" ∷ ep_ptr ↦ ev ∗
      "Hlt" ∷ levelTok 0 ∗ "defer" ∷ defer ↦ dv ∗
      "#Hdv" ∷ □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val #dv) (Val #())) {{ Ψ }}) ∗
      "Hclsl" ∷ clsl ↦* (cs ++ List.replicate (addrs.length - cs.length) (zero_val Loc)) ∗
      "#Hready" ∷ ([∗list] c;a ∈ cs;addrs.take j, Ready c a) ∗
      "%Hj" ∷ ⌜j ≤ addrs.length ∧ cs.length = j⌝ : IProp GF)
      $$ [i ix ep Hlt defer Hclsl]
  · iexists 0, _, _, [], _
    simp only [List.length_nil, Nat.sub_zero, List.nil_append, List.take_zero]
    iframe
    isplitr
    · iintro !> %Ψ HΨ
      wp_auto
      (try iexact HΨ)
    isplitl [Hclsl]
    · iExactEq Hclsl; rw [hkn]
    isplitl
    · iapply BigSepL2.bigSepL2_nil.2; iempintro
    ipureintro; exact ⟨Nat.zero_le _, trivial⟩
  wp_for HI
  by_cases hj : j < addrs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z eps.len := by word
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    obtain ⟨x, hx⟩ : ∃ x, addrs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    have hxok := Hok x (List.mem_of_getElem? hx)
    wp_apply (wp_load_slice_index eps (sint.Z (W64 (j : Int))) addrs DFrac.discard x h0) $$ [] as -
    · iframe #; ipureintro; rw [hsj]; exact hx
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoString) (l := [x])
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    imod ownSlice_persist _ _ _ $$ Hlit with #Hlit
    (try wp_auto)
    wp_apply (wp_new _ x (Classical.choice hV) Htb (addrOk_plainEndpoint hxok)
      (addrOk_passthroughBytes hxok)) $$ [$Hlt] as %cl %cerr ⟨Hlt, Hcl⟩
    · iframe #
    icases Hcl with (⟨%Hcerr, #Hnc, -, -, -, #HM⟩ | %Hcfail)
    rotate_left
    · obtain ⟨Hcerr, -⟩ := Hcfail
      cases cerr with
      | nil => exact absurd rfl Hcerr
      | ok ei => ?_
      (try wp_auto)
      wp_apply wp_ended as %r -
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      wp_apply Hdv
      (try wp_auto)
      iapply HΦ; iframe Hlt
    subst Hcerr
    (try wp_auto)
    ihave %Hcll := ownSlice_len $$ Hclsl
    have hcl : (cs ++ List.replicate (addrs.length - cs.length) (zero_val Loc)).length = addrs.length := by
      simp; omega
    rw [hcl] at Hcll
    have hcc : sint.Z (W64 (j : Int)) < sint.Z clsl.len := by word
    (try simp only [h0, hcc, _root_.and_self, ↓reduceIte])
    wp_apply (wp_store_slice_index clsl (sint.Z (W64 (j : Int))) _ cl) $$ [Hclsl] as Hclsl
    · iframe Hclsl; ipureintro; rw [hcl]; constructor <;> word
    (try wp_auto)
    ihave #Hmx := BigSepL.bigSepL_lookup hx $$ Hmembers
    ihave #HR : Ready cl x $$ []
    · iapply ready cl x; iframe HM Hmx
    ihave #Hclose := isNewClient_close cl _ _ $$ Hnc
    ihave ⟨%dv', defer, #Hdv'⟩ : iprop(∃ dv' : GoFunc, defer ↦ dv' ∗
        □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val #dv') (Val #())) {{ Ψ }})) $$ [defer]
    · iexists _
      iframe defer
      iintro !> %Ψ HΨ
      wp_auto
      wp_apply wp_Close as %ce -
      · iframe #
      (try wp_auto)
      iapply Hdv
      iexact HΨ
    iclear Hdv
    wp_for_post
    iframe
    iexists j+1, _, x, cs ++ [cl], dv'
    rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
    iframe; iframe #
    isplitl [Hclsl]
    · iExactEq Hclsl
      rw [hsj, ← Hj.2, set_replicate_snoc _ _ _ _ (by omega)]
      simp
    isplitl []
    · rw [List.take_add_one, hx, Option.toList_some]
      iapply BigSepL2.bigSepL2_snoc.2
      iframe Hready HR
    ipureintro; simp; omega
  have hfin : j = addrs.length := by omega
  have hcl : cs.length = addrs.length := by omega
  have hcsne : cs ≠ [] := fun h => hne (List.eq_nil_of_length_eq_zero (by rw [← hcl, h]; rfl))
  have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z eps.len := by word
  simp only [hc, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  simp only [hcl, Nat.sub_self, List.replicate_zero, List.append_nil, hfin, List.take_length]
  ipersist Hclsl
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave %Hcll := ownSlice_len $$ Hclsl
  ipersist clis
  ipersist eps
  ipersist rounds

  ihave IR : (∃ rv nv : w64, "r" ∷ r_ptr ↦ rv ∗ "n" ∷ n_ptr ↦ nv ∗ "Hlt" ∷ levelTok 0 : IProp GF) $$ [r n Hlt]
  · iexists _, _; iframe
  wp_for IR
  wp_if_destruct
  · rename_i hr
    wp_apply wp_pick eps.len as %x %Hx
    have hpos : 0 < sint.Z eps.len := by
      have := List.length_pos_iff.2 hne
      word
    have h0 : 0 ≤ sint.Z x := Hx.1
    have hlt : sint.Z x < sint.Z eps.len := Hx.2.1 hpos
    have hcc : sint.Z x < sint.Z clsl.len := by word
    have hxa : (sint.Z x).toNat < addrs.length := by word
    have hxc : (sint.Z x).toNat < cs.length := by omega
    obtain ⟨a, ha⟩ : ∃ a, addrs[(sint.Z x).toNat]? = some a := ⟨_, List.getElem?_eq_getElem hxa⟩
    obtain ⟨cl, hcli⟩ : ∃ cl, cs[(sint.Z x).toNat]? = some cl := ⟨_, List.getElem?_eq_getElem hxc⟩
    ihave #Hcli := BigSepL2.bigSepL2_lookup (Φ := fun _ c ep => Ready c ep) hcli ha $$ Hready
    (try wp_auto)
    (try simp only [h0, hcc, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index clsl (sint.Z x) cs DFrac.discard cl h0 $$ [] as -
    · iframe #; ipureintro; exact hcli
    wp_apply wp_dgRefused cl a (W32 0) go!"3.8" $$ [$Hpkg $Hlt $Hcli] as Hlt
    · ipureintro; exact ⟨by decide, srvDgAllowed_38, by decide⟩
    (try wp_auto)
    (try simp only [h0, hcc, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index clsl (sint.Z x) cs DFrac.discard cl h0 $$ [] as -
    · iframe #; ipureintro; exact hcli
    wp_apply wp_dgRefused cl a (W32 1) go!"3.6" $$ [$Hpkg $Hlt $Hcli] as Hlt
    · ipureintro; exact ⟨by decide, srvDgAllowed_36, by decide⟩
    (try wp_auto)
    (try simp only [h0, hcc, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index clsl (sint.Z x) cs DFrac.discard cl h0 $$ [] as -
    · iframe #; ipureintro; exact hcli
    wp_apply wp_dgReq cl a (W32 2) go!"" $$ [$Hpkg $Hlt $Hcli] as %ok1 ⟨Hlt, -⟩
    · ipureintro; exact ⟨fun h => absurd h (by decide), by decide⟩
    (try wp_auto)
    (try simp only [h0, hcc, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index clsl (sint.Z x) cs DFrac.discard cl h0 $$ [] as -
    · iframe #; ipureintro; exact hcli
    (try wp_auto)
    (try simp only [h0, hlt, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index eps (sint.Z x) addrs DFrac.discard a h0 $$ [] as -
    · iframe #; ipureintro; exact ha
    wp_apply wp_dgNotEnabled cl a $$ [$Hpkg $Hlt $Hcli] as Hlt
    (try wp_auto)
    (try simp only [h0, hcc, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index clsl (sint.Z x) cs DFrac.discard cl h0 $$ [] as -
    · iframe #; ipureintro; exact hcli
    wp_apply wp_dgReq cl a (W32 0) go!"3.7" $$ [$Hpkg $Hlt $Hcli] as %ok2 ⟨Hlt, -⟩
    · ipureintro; exact ⟨fun h => absurd h (by decide), by decide⟩
    cases ok2 <;>
    · (try wp_auto)
      wp_for_post
      iframe
      iexists _, _
      iframe
  rename_i hr
  (try simp only [hr, _root_.decide_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte])
  (try wp_auto)
  wp_apply wp_Itoa as %sn -
  (try wp_auto)
  wp_apply Hdv
  (try wp_auto)
  iapply HΦ
  iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
