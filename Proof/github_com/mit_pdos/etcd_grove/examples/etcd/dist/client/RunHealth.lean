/- Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/RunHealth.lean`: as `RunMoveLeader` (one client per member until every loop has
finished; a failed constructor runs the cleanup of the earlier clients), after the proxy check. Lean-first. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunHealth
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.healthRound
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.proxyEnvSet
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintJoin
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport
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

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcdstart

attribute [-instance] pure_wp_slice_for_range

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- A member's client, as `newClient([ep])` made it. -/
private def healthNew (cl : Loc) (ep : GoString) : IProp GF := iprop(∃ V : WEnv GF, isNewClient cl [ep] V)

private instance healthNew_persistent (cl : Loc) (ep : GoString) : Persistent (healthNew (GF := GF) cl ep) := by
  unfold healthNew; infer_instance

/-- The clients and the health addresses, member by member, from the share. -/
private theorem healthMembers_of_new [π : NetProtoGS] (γk : KVNames) (cs : List Loc) (eps heps : List GoString) :
    ([∗list] c;a ∈ cs;eps, healthNew c a) ∗
      ([∗list] ep;hep ∈ eps;heps, healthPeer (Gg := hG.goose_globalGS) γk ep hep) ⊢
      [∗list] c;h ∈ cs;heps, healthMember γk c h := by
  induction cs generalizing eps heps with
  | nil =>
    iintro ⟨#H1, #H2⟩
    ihave %h1 := BigSepL2.bigSepL2_length $$ H1
    ihave %h2 := BigSepL2.bigSepL2_length $$ H2
    obtain rfl : eps = [] := List.eq_nil_of_length_eq_zero h1.symm
    obtain rfl : heps = [] := List.eq_nil_of_length_eq_zero h2.symm
    iapply BigSepL2.bigSepL2_nil.2; iempintro
  | cons c cs ih =>
    iintro ⟨#H1, #H2⟩
    ihave %h1 := BigSepL2.bigSepL2_length $$ H1
    ihave %h2 := BigSepL2.bigSepL2_length $$ H2
    cases eps with
    | nil => simp at h1
    | cons e eps =>
    cases heps with
    | nil => simp at h2
    | cons h heps =>
    icases BigSepL2.bigSepL2_cons.1 $$ H1 with ⟨#Hc, #H1'⟩
    icases BigSepL2.bigSepL2_cons.1 $$ H2 with ⟨#Hp, #H2'⟩
    iapply BigSepL2.bigSepL2_cons.2
    isplitl []
    · iunfold healthNew at Hc
      icases Hc with ⟨%V, #Hc⟩
      iunfold healthPeer at Hp
      icases Hp with ⟨-, %g, #Hr, #Hh⟩
      iunfold healthMember
      iexists g
      iframe Hh
      iapply (healthClient_of_new γk (kvFloorSeen g) c e V)
      iframe #
    · iapply (ih eps heps)
      iframe #

theorem RunHealth.wp_proof [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [π : NetProtoGS]
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_new : newClient.maintSpec (GF := GF) (hG := hG))
    (wp_NewTimeoutTransport : transport.NewTimeoutTransport.spec (GF := GF) (hG := hG))
    (wp_round : healthRound.spec (GF := GF) (hG := hG))
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    RunHealth.spec (GF := GF) (hG := hG) := by
  intro eps heps stops addrs haddrs sts loops rounds hV Htb hne
  wp_start as ⟨Hlt, #Heps, #Hheps, #Hstops, #Hshare⟩
  ihave %Hlen := ownSlice_len $$ Heps
  ihave %Hhlen := ownSlice_len $$ Hheps
  ihave %Hslen := ownSlice_len $$ Hstops
  iunfold healthShare at Hshare
  icases Hshare with ⟨%γk, #Hupd, #Hpeers, #Hloc⟩
  ihave %Hpl := BigSepL2.bigSepL2_length $$ Hpeers
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hloc
  have hl1 : heps.len = eps.len := by word
  have hl2 : stops.len = eps.len := by word
  ihave %Hok := healthPeer_addrOk γk addrs haddrs $$ Hpeers
  ihave #Ptl : isPkgInit (PROP := IProp GF) pkg_id.internal.testlog $$ []
  · iPkgInit
  ihave #Ptr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  simp only [hl1, hl2, ne_eq, not_true_eq_false, _root_.decide_true, _root_.decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  (try simp only [hl1, hl2, _root_.decide_true, _root_.decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
  (try wp_auto)
  wp_apply wp_proxyEnvSet as %px Hpx
  cases px
  rotate_left
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hpx with #Hnp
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
      "#Hready" ∷ ([∗list] c;a ∈ cs;addrs.take j, healthNew c a) ∗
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
    icases Hcl with (⟨%Hcerr, #HN, -, -, -, #HM⟩ | %Hcfail)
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
    ihave #HR : healthNew cl x $$ []
    · iunfold healthNew; iexists _; iexact HN
    ihave #Hclose := isNewClient_close cl [x] _ $$ HN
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
  ihave #Hmem := healthMembers_of_new γk cs addrs haddrs $$ [$Hready $Hpeers]
  ihave #Hops : maintMembers (healthMember γk) clsl heps $$ []
  · iunfold maintMembers
    iexists cs, haddrs
    iframe Hclsl Hheps Hmem
    ipureintro
    exact hcsne
  wp_apply (wp_NewTimeoutTransport _ _ _ _ (by unfold transport.tlsEmpty; exact ⟨rfl, rfl⟩)) as %tr %terr Htr
  icases Htr with (%Hterr | ⟨%Hterr, #Hrt⟩)
  · cases terr with
    | nil => exact absurd rfl Hterr
    | ok ei => ?_
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    wp_apply Hdv
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hterr
  ihave #Htr : healthTransport tr $$ []
  · iunfold healthTransport; iframe Hnp Hrt
  (try wp_auto)
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  imod isHealthCount_alloc «$r0_ptr» ⊤ $$ «$r0» with #Hcnt
  imod maintJoin.init wg_ptr Htb $$ wg with Hwg
  ipersist clis
  ipersist heps
  ipersist stops
  ipersist tr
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
      · wp_apply wp_round clsl heps stops haddrs sts tr «$r0_ptr» γk $$ [$Hpkg $Hlt $Hupd $Hops $Hheps $Hstops $Hloc $Htr $Hcnt] as Hlt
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

  wp_apply (maintJoin.wp_Wait wg_ptr k) $$ [$Hsync $Hwg]
  (try wp_auto)

  -- Keep the mutex through both reads used to build the result note.
  iunfold isHealthCount at Hcnt
  icases Hcnt with ⟨%γ, #Hmu⟩
  wp_apply wp_Lock γ _ (healthCountInv «$r0_ptr») $$ [$Hsync $Hmu] as ⟨Hown, Hinv⟩
  iunfold healthCountInv at Hinv
  icases Hinv with ⟨%d, %h, Hd, Hh⟩
  (try wp_auto)
  wp_apply wp_Itoa as %sd -
  (try wp_auto)
  wp_apply wp_Itoa as %sh -
  (try wp_auto)
  wp_apply wp_Unlock γ _ (healthCountInv «$r0_ptr») $$ [Hown Hd Hh]
  · iframe Hmu Hown
    inext
    iapply healthCountInv_close «$r0_ptr» d h
    iframe Hd Hh
  (try wp_auto)
  wp_apply Hdv
  (try wp_auto)
  iapply HΦ
  iframe Hlt

end

end etcd_dist_client
end EtcdGrove
end Perennial
