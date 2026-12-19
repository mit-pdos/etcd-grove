/- RunMaint keeps one client for each member until every worker and the
final alarm pass have finished. A failed constructor also runs the cleanup
for every earlier client. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintJoin
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintRound
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.MembersDefs
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Spec.strconv.Itoa
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4800000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcdstart

attribute [-instance] pure_wp_slice_for_range

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

abbrev RunMaint.spec (Member : GoString → IProp GF) : Prop :=
  ∀ (eps : GoSlice) (addrs : List GoString) (loops rounds : w64),
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 30 →
  addrs ≠ [] → (∀ a ∈ addrs, Net.addrOk a = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
     levelTok 0 ∗ eps ↦*□ addrs ∗ ([∗list] ep ∈ addrs, Member ep) }}
    (App (App (App (Val (@! client.RunMaint)) (Val #eps)) (Val #loops)) (Val #rounds))
  {{ (r : client.Result), RET #r; levelTok 0 }}

theorem RunMaint.wp_proof
    (Member : GoString → IProp GF) [∀ ep, Persistent (Member ep)]
    (Ready : Loc → GoString → IProp GF) [∀ cl ep, Persistent (Ready cl ep)]
    (ready : ∀ cl ep, isMaintenanceClient cl ep ∗ Member ep ⊢ Ready cl ep)
    (wp_new : newClient.maintSpec (GF := GF) (hG := hG))
    (wp_round : maintOpSpec Ready client.maintRound)
    (wp_alarm : alarmCheck.spec Ready)
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    RunMaint.spec Member := by
  intro eps addrs loops rounds hV Htb hne Hok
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
    icases Hcl with (⟨%Hcerr, -, -, -, -, #HM⟩ | %Hcfail)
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
    iunfold isMaintenanceClient at HM
    icases HM with ⟨%mp, %conn, -, -, #Hcore, -⟩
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
  simp only [hcl, Nat.sub_self, List.replicate_zero, List.append_nil, hfin, List.take_length] at *
  ipersist Hclsl
  ihave #Hops : maintMembers Ready clsl eps $$ []
  · iunfold maintMembers
    iexists cs, addrs
    iframe Hclsl Heps Hready
    ipureintro
    exact hcsne
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  imod isMaintCount_alloc «$r0_ptr» ⊤ $$ «$r0» with #Hcnt
  imod maintJoin.init wg_ptr Htb $$ wg with Hwg
  ipersist clis
  ipersist eps
  ipersist cnt
  ipersist rounds

  -- Each Add hands one pending Done to the new worker.
  ihave IL : (∃ (lv : w64) (k : Nat),
      "l" ∷ l_ptr ↦ lv ∗ "Hlt" ∷ levelTok 0 ∗ "Hwg" ∷ maintJoin.adder wg_ptr k : IProp GF)
      $$ [l Hlt Hwg]
  · iexists _, 0; iframe
  wp_for IL
  wp_if_destruct
  · wp_apply (maintJoin.wp_Add wg_ptr k) $$ [$Hsync $Hwg $Hlt] as ⟨Hwg, Hpend⟩
    wp_apply (maintJoin.wp_fork wg_ptr) $$ [$Hpend] []
    · iintro Hdone Hlt
      wp_auto
      ihave IR : (∃ rv : w64, "r" ∷ r_ptr ↦ rv ∗ "Hlt" ∷ levelTok 0 : IProp GF) $$ [r Hlt]
      · iexists _; iframe
      wp_for IR
      wp_if_destruct
      · wp_apply wp_round clsl eps «$r0_ptr» $$ [$Hpkg $Hlt $Hops $Hcnt] as Hlt
        wp_for_post
        iframe
        iexists _
        iframe
      wp_apply (maintJoin.wp_Done wg_ptr) $$ [$Hsync $Hdone $Hlt] as Hthread
      iframe Hthread
    iintro Hlt
    (try wp_auto)
    wp_for_post
    iframe
    iexists _, k+1
    iframe

  -- After Wait, check every endpoint once more, even with zero workers.
  wp_apply (maintJoin.wp_Wait wg_ptr k) $$ [$Hsync $Hwg]
  rename_i key_ptr
  irename : (key_ptr ↦ zero_val w64 : IProp GF) => key
  ihave %Hclen := ownSlice_len $$ Hclsl
  ihave %Hsize := BigSepL2.bigSepL2_length (Φ := fun _ c ep => Ready c ep)
    (l1 := cs) (l2 := addrs) $$ Hready
  ihave IA : (∃ (t : Nat) (iv : w64),
      "i" ∷ i_ptr ↦ W64 t ∗ "key" ∷ key_ptr ↦ iv ∗ "Hlt" ∷ levelTok 0 ∗
      "%Ht" ∷ ⌜t ≤ addrs.length⌝ : IProp GF) $$ [i key Hlt]
  · iexists 0, _
    iframe
    ipureintro; omega
  wp_for IA
  by_cases ht : t < addrs.length
  · have hc : sint.Z (W64 (t : Int)) < sint.Z eps.len := by word
    have h0 : 0 ≤ sint.Z (W64 (t : Int)) := by word
    have hst : (sint.Z (W64 (t : Int))).toNat = t := by word
    simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    obtain ⟨a, ha⟩ : ∃ a, addrs[t]? = some a := ⟨_, List.getElem?_eq_getElem ht⟩
    have ht' : t < cs.length := by omega
    obtain ⟨cl, hcli⟩ : ∃ cl, cs[t]? = some cl := ⟨_, List.getElem?_eq_getElem ht'⟩
    wp_apply wp_load_slice_index eps (sint.Z (W64 (t : Int))) addrs DFrac.discard a h0 $$ [] as -
    · iframe #; ipureintro; rw [hst]; exact ha
    (try wp_auto)
    have hcc : sint.Z (W64 (t : Int)) < sint.Z clsl.len := by word
    (try simp only [h0, hcc, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index clsl (sint.Z (W64 (t : Int))) cs DFrac.discard cl h0 $$ [] as -
    · iframe #; ipureintro; rw [hst]; exact hcli
    ihave #Hcl := BigSepL2.bigSepL2_lookup (Φ := fun _ c ep => Ready c ep) hcli ha $$ Hready
    wp_apply wp_alarm cl a «$r0_ptr» $$ [$Hpkg $Hlt $Hcl $Hcnt] as Hlt
    wp_for_post
    iframe
    iexists t+1, _
    rw [show W64 (t : Int) + W64 1 = W64 ((t + 1 : Nat) : Int) by word]
    iframe
    ipureintro; omega
  have hexit : ¬ sint.Z (W64 (t : Int)) < sint.Z eps.len := by word
  simp only [hexit, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)

  -- Keep the mutex through all three reads used to build the result note.
  iunfold isMaintCount at Hcnt
  icases Hcnt with ⟨%γ, #Hmu⟩
  wp_apply wp_Lock γ _ (maintCountInv «$r0_ptr») $$ [$Hsync $Hmu] as ⟨Hown, Hinv⟩
  iunfold maintCountInv at Hinv
  icases Hinv with ⟨%d, %h, %a, Hd, Hh, Ha⟩
  (try wp_auto)
  wp_apply wp_Itoa as %sd -
  (try wp_auto)
  wp_apply wp_Itoa as %sh -
  (try wp_auto)
  wp_apply wp_Itoa as %sa -
  wp_apply wp_Unlock γ _ (maintCountInv «$r0_ptr») $$ [Hown Hd Hh Ha]
  · iframe Hmu Hown
    inext
    iapply maintCountInv_close «$r0_ptr» d h a
    iframe Hd Hh Ha
  (try wp_auto)
  wp_apply Hdv
  (try wp_auto)
  iapply HΦ
  iframe Hlt

end
end etcd_dist_client
end EtcdGrove
end Perennial
