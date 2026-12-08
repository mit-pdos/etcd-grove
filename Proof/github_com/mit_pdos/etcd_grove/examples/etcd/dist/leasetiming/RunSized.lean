/-
Lean-first (no Rocq counterpart).

The proof of `RunSized` (`Spec/.../dist/leasetiming/RunSized.lean`): `perclient.History` with the library state
`libState`, `Gen`'s inputs (`genOk`), the per-call resources `P` of client `c`'s node `ns[c]` and the counter clock at
`nroot.@"ltClock"` (apart from `lintestN`); its `applySpecId` for `apply(c, in) = Do(nodes[c], in, codec, d)` loads
the node's address, the codec and the deadline and is then `ltDo.law`'s call. The history it returns is linearizable
and its operations' `ioOk` holds, so porcupine's `CheckOperationsVerbose` (with `Model()`'s `isModelP`) never says
`Illegal`: no panic.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunSized
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Codec
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Attempt
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Gen
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Model
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.History
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.CounterClock
public import Spec.github_com.anishathalye.porcupine.CheckOperationsVerboseP

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.mit_pdos.etcd_grove.examples.lib
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- A big separating conjunction over a list, by index (`remote`'s `Run.lean` has the same). -/
theorem bigSepL_range_getD' {A : Type} [Inhabited A] (L : List A) (Q : A → IProp GF) :
    ([∗list] a ∈ L, Q a) ⊢ [∗list] c ∈ List.range L.length, Q (L.getD c default) := by
  have hL : (List.range L.length).map (fun c => L.getD c default) = L := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  conv => lhs; rw [← hL]
  rw [BigSepL.bigSepL_map]

set_option maxHeartbeats 1600000 in
theorem RunSized.wp_proof
    (wp_Codec : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Codec.spec (GF := GF) (hG := hG))
    (wp_Attempt : Attempt.spec (GF := GF) (hG := hG))
    (wp_Gen : Gen.spec (GF := GF) (hG := hG))
    (wp_Model : Model.spec (GF := GF) (hG := hG))
    (wp_History : perclient.History.spec (GF := GF) (hG := hG))
    (wp_CounterClock : lintest.CounterClock.spec (GF := GF) (hG := hG))
    (wp_Check : EtcdGrove.porcupine.CheckOperationsVerbose.specP (GF := GF) (hG := hG)) :
    RunSized.spec (GF := GF) (hG := hG) := by
  intro U libState Eapp P pfx nkeys maxWait nodes ns caches ops maxTTL hlaw hE hrb hnk hlen hops hmul
  wp_start as ⟨#Hns, #Hmap, #Hsvc, Hlib, Hcalls⟩
  ihave #Ppc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient $$ []
  · iPkgInit
  ihave #Prm : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Ppo : isPkgInit (PROP := IProp GF) pkg_id.github_com.anishathalye.porcupine $$ []
  · iPkgInit
  ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  (try wp_auto)
  wp_apply (wp_Codec U) as %cd #Hcd
  (try wp_auto)
  ipersist codec
  wp_apply wp_Attempt maxTTL as %dv %Hd
  (try wp_auto)
  ipersist d
  ipersist nodes
  (try wp_auto)
  wp_apply wp_Gen pfx nkeys caches maxTTL maxWait as %gen #Hgen
  wp_apply wp_CounterClock (nroot.@"ltClock") hrb as %clock ⟨%clockVal, #Hclock, Ht0⟩
  (try wp_auto)
  ihave %Hal := ownSlice_len _ _ _ $$ Hns
  ihave Hcalls := bigSepL_range_getD' ns _ $$ Hcalls
  rw [Hal.1]
  wp_apply wp_History LtSt (lintest.LinFam.const (ltS (GF := GF) (ltKeys pfx nkeys))) _ gen clock
    (genOk pfx nkeys caches maxTTL maxWait) (fun _ _ _ => iprop(True)) libState
    (fun c => P (ns.getD c default)) clockVal (W64 0) Eapp ↑(nroot.@"ltClock") nodes.len ops false
    $$ [Hlib Ht0 Hcalls] as %hsl %hs ⟨%Lf, Hh, -, #Hio, -, -, -, %Hhist⟩
  · iframe
    iframe #
    isplitr
    · iapply perclient.applySpecId_const
      unfold perclient.applySpecId
      iintro %id %x
      imodintro
      iintro %Φ' ⟨%Hid, #Hx, Htt, HP⟩ HAU
      (try wp_auto)
      simp only [Hid, and_self, ↓reduceIte]
      have hlt : (sint.Z id).toNat < ns.length := by
        have e : sint.nat nodes.len = (sint.Z nodes.len).toNat := rfl
        omega
      obtain ⟨a, ha⟩ : ∃ a, ns[(sint.Z id).toNat]? = some a := ⟨_, List.getElem?_eq_getElem hlt⟩
      ihave #Ha := BigSepL.bigSepL_lookup
        (Φ := fun _ a => svcAddr (Gg := hG.goose_globalGS) (ltSvc U).toRSvc a) ha $$ Hsvc
      wp_apply wp_load_slice_index nodes (sint.Z id) ns DFrac.discard a Hid.1 $$ [Hns] as -
      · iframe Hns
        ipureintro
        exact ha
      have hga : ns.getD (sint.nat id) default = a := by
        simp only [List.getD_eq_getElem?_getD]
        rw [show sint.nat id = (sint.Z id).toNat from rfl, ha]
        rfl
      simp only [hga]
      (try wp_auto)
      ihave #Hl := hlaw id a cd dv x Hd $$ Prm Hmap Ha Hcd
      wp_apply Hl $$ [Htt HP] [HAU «$res0»]
      · iframe
        iframe #
      imod HAU with ⟨%s, Hlib, Hcl⟩
      imodintro
      iexists s
      iframe Hlib
      iintro %s' %o Hst
      imod Hcl $$ Hst with Hk
      imodintro
      iintro %o' ⟨%Hq, Hio, Htt⟩
      (try wp_auto)
      iapply Hk
      iframe
      ipureintro
      exact Hq
    unfold perclient.addBudget
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro
    have e : sint.nat nodes.len = (sint.Z nodes.len).toNat := rfl
    refine ⟨by omega, hE, mask_ndot_ne' nroot "lintest" "ltClock" (by decide), Hal.2, hops, Or.inl (by
      rw [Hal.1, e] at hmul; rw [Int.toNat_of_nonneg Hal.2] at hmul; exact hmul)⟩
  have hks : (ltKeys pfx nkeys).length < 2 ^ 32 := by
    simp only [ltKeys, List.length_map, List.length_range]
    omega
  wp_apply wp_Model (ltKeys pfx nkeys) hks as %mdl #Hmdl
  (try wp_auto)
  imod ownSlice_persist _ _ _ $$ Hh with #Hh
  wp_apply wp_Check LtSt (ltS (GF := GF) (ltKeys pfx nkeys)) mdl hsl hs DFrac.discard (W64 0)
    as %r %info %Hr
  · iframe #
    ipureintro
    exact Hhist.1
  (try wp_auto)
  wp_if_destruct
  · exfalso
    rcases Hr with h | ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact h Hhist.2.1
    · exact absurd h (by decide)
  (try wp_auto)
  iapply HΦ
  iframe #
  ipureintro
  refine ⟨Hhist.2.1, ?_⟩
  have e : sint.nat nodes.len = (sint.Z nodes.len).toNat := rfl
  rw [Hhist.2.2.1]
  rw [Hal.1, e, Int.toNat_of_nonneg Hal.2] at hmul
  exact hmul

end proof

end leasetiming
end EtcdGrove
end Perennial
