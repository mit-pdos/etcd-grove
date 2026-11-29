/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/AwaitAccept.lean`. Lean-first; k8s-dist
K8-49. The range loop over `addrs` (early `return false`), each address's inner loop over `acceptTries`:
`net.DialTimeout` with the address's `addrProto` (`dial_rdl_au`), on success the connection closed (`close_au`,
as `lib/remote`'s `attempt`), on failure `time.Sleep`. The answer is unconstrained.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AwaitAccept
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Pkg
public import Net.Spec.net.DialTimeout
public import Net.Spec.net.Conn__Close
public import Perennial.Spec.time.Sleep

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

attribute [-instance] pure_wp_slice_for_range

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem AwaitAccept.wp_proof (wp_DialTimeout : net.DialTimeout.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG)) :
    AwaitAccept.spec (GF := GF) (hG := hG) := by
  intro π addrs addrsL
  wp_start as ⟨#Hs, #Hps⟩
  ihave #Hrem : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave ⟨%et, #Het⟩ := github_com.mit_pdos.etcd_grove.examples.lib.remote.et_init $$ Hrem
  ihave ⟨%ed, #Hed⟩ := github_com.mit_pdos.etcd_grove.examples.lib.remote.ed_init $$ Hrem
  ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · iPkgInit
  (try wp_auto)
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  (try wp_auto)
  ihave HI : (∃ (j : Nat) (av : GoString) (rv : Bool),
      "i" ∷ i_ptr ↦ W64 j ∗ "a" ∷ a_ptr ↦ av ∗ "res" ∷ «$res0_ptr» ↦ rv ∗
      "%Hj" ∷ ⌜j ≤ addrsL.length⌝ : IProp GF) $$ [i a «$res0»]
  · iexists 0, _, _
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hj : j < addrsL.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z addrs.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    (try wp_auto)
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    have hj1 : j + 1 ≤ addrsL.length := by omega
    obtain ⟨x, hx⟩ : ∃ x, addrsL[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index addrs (sint.Z (W64 (j : Int))) addrsL DFrac.discard x h0) $$ [] as -
    · iframe #; ipureintro; rw [hsj]; exact hx
    (try wp_auto)
    ihave ⟨%P, %Q, #Hap⟩ := (BigSepL.bigSepL_lookup (Φ := fun _ (a : GoString) =>
        iprop(∃ P Q, addrProto (Gg := hG.goose_globalGS) a P Q)) hx) $$ Hps
    ihave %Hok := addrTok_ok x $$ [Hap]
    · iapply addrProto_tok $$ Hap
    ihave HJ : (∃ (k : w64) (u : Bool), "t" ∷ t_ptr ↦ k ∗ "up" ∷ up_ptr ↦ u : IProp GF) $$ [t up]
    · iexists _, _
      iframe
    wp_for HJ
    by_cases hk : sint.Z k < sint.Z (W64 300)
    · simp only [decide_eq_true hk]
      (try wp_auto)
      cases u
      · simp only [Bool.not_false, _root_.decide_true, ↓reduceIte]
        (try wp_auto)
        wp_apply wp_DialTimeout go!"tcp" net.tcpNet_tcp x (W64 1000000000) et ed iprop(True)
            (fun cn => iprop(connEnd (Gg := hG.goose_globalGS) cn false P Q [] [] ∗
              connFresh (Gg := hG.goose_globalGS) cn false ∗
              rdlTok (Gg := hG.goose_globalGS) cn false false)) $$ []
          as %c %err (⟨%Herr, %cn, #Hc, ⟨Hend, -, -⟩⟩ | ⟨-, %x', %e, -, #Herr, -⟩)
        · (try iframe HnetPk)
          iframe Het Hed
          isplitr
          · ipureintro; exact Hok
          isplit
          · itrivial
          · iapply dial_rdl_au x P Q $$ Hap
        · subst Herr
          unfold net.isConn
          icases Hc with ⟨%tc, %la, %ra, %Hct, #Hca⟩
          subst Hct
          (try wp_auto)
          unfold connEnd
          icases Hend with ⟨Hsend, -⟩
          ihave #Hconn := sendTok_connIs cn false P [] $$ Hsend
          wp_apply wp_Close tc cn false x la ra (fun _ => iprop(True)) $$ [] as %err'' -
          · iframe Hca
            imod close_au cn false $$ Hconn with ⟨%st, %dd, Hst, Hdd, Hcl⟩
            imodintro
            iexists st, dd
            iframe Hst Hdd
            iintro %res %st' %d' %Hd Hst Hdd
            imod Hcl $$ %res %st' %d' %Hd Hst Hdd with -
            imodintro
            itrivial
          (try wp_auto)
          wp_for_post
          iframe
          iexists _, _
          iframe
        · icases net.opErr_netErr _ _ _ _ _ $$ Herr with %Hne
          obtain ⟨pe, rfl⟩ := Hne
          (try wp_auto)
          wp_apply wp_Sleep
          (try wp_auto)
          wp_for_post
          iframe
          iexists _, _
          iframe
      · simp only [Bool.not_true, decide_false, Bool.false_eq_true, show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
        (try wp_auto)
        wp_for_post
        iframe
        iexists (j + 1), x, rv
        rw [hw]
        iframe
        ipureintro; exact hj1
    · simp only [decide_eq_false hk]
      (try wp_auto)
      simp only [decide_false, Bool.false_eq_true, show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide), _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      cases u
      · (try wp_auto)
        wp_for_post
        (try wp_auto)
        iapply HΦ
        itrivial
      · (try wp_auto)
        wp_for_post
        iframe
        iexists (j + 1), x, rv
        rw [hw]
        iframe
        ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z addrs.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    iapply HΦ
    itrivial

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
