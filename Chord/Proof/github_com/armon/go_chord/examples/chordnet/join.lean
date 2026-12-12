/- Lean-first (no Rocq counterpart).

The proof of `chordnet.join.spec`: `Create`, or `Join` through a random other node until one succeeds
(its address speaks the wire: `chordNet` at that node's vnode 0).
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.join
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.Config
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.ms
public import Chord.Spec.github_com.armon.go_chord.Create
public import Chord.Spec.github_com.armon.go_chord.Join
public import Perennial.Spec.math.rand.Intn
public import Perennial.Spec.time.Sleep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.armon.go_chord.examples.chordnet

open github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : Net.NetProtoGS]

set_option goose.wp.extras true

theorem join.wp_proof
    (wp_Config : Config.spec (GF := GF) (hG := hG))
    (wp_ms : ms.spec (GF := GF) (hG := hG))
    (wp_Create : Create.spec (GF := GF) (hG := hG))
    (wp_Join : Join.spec (GF := GF) (hG := hG))
    (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG)) :
    join.spec (GF := GF) (hG := hG) := by
  intro v d i t create hfips hwf hi htb
  wp_start as ⟨#Hd, #Htcp, #Hn, Htok⟩
  ihave #Hd' := Hd
  iunfold chord_dist.deployRepr at Hd'
  ihave %Hls := ownSlice_len _ _ _ $$ Hd'
  obtain ⟨a, ha⟩ : ∃ a, d.nodes[uint.nat i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
  have ham : a ∈ d.nodes := List.mem_of_getElem? ha
  have hown := chord_dist.ownVnodes_depl d a ham
  wp_auto
  wp_if_destruct
  · -- join through another node, until a join succeeds
    wp_for
    wp_apply wp_Intn as %j %Hj
    · ipureintro; have := hwf.1; word
    have hjl : uint.nat j < d.nodes.length := by word
    obtain ⟨b, hb⟩ : ∃ b, d.nodes[uint.nat j]? = some b := ⟨_, List.getElem?_eq_getElem hjl⟩
    have hbm : b ∈ d.nodes := List.mem_of_getElem? hb
    wp_if_destruct
    · wp_apply wp_ms (W64 20) (by word) as %x -
      wp_apply wp_Sleep
      wp_for_post
      iframe
    · wp_apply wp_Config v d i a ha as %c ⟨%cv, Hc, %Hcv⟩
      · iframe #
      have h0 : 0 ≤ sint.Z j := Hj.1
      try wp_auto
      simp only [h0, Hj.2, _root_.and_self, ↓reduceIte]
      have hsk : (sint.Z j).toNat = uint.nat j := by word
      wp_apply (wp_load_slice_index v.Nodes' (sint.Z j) d.nodes DFrac.discard b h0) $$ [] as -
      · iframe #; ipureintro; rw [hsk]; exact hb
      ihave #Hb : chordAddr (Gg := hG.goose_globalGS) (chord_dist.isDeplVnode d) b $$ []
      · iapply (chordNet_addr (Gg := hG.goose_globalGS) _ ⟨chordId b 0, b⟩
          (chord_dist.ownVnodes_depl d b hbm 0 (by decide))) $$ Hn
      wp_apply wp_Join (chord_dist.isDeplVnode d) c cv t b hfips Hcv.2 (by rw [Hcv.1]; exact hown)
        htb $$ [Hc Htok] as %r %err ⟨Htok, Hres⟩
      · iframe
        iframe #
      icases Hres with (%Herr | ⟨%Herr, #Hring⟩)
      · obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
          cases err with
          | nil => exact absurd rfl Herr
          | ok e => exact ⟨e, rfl⟩
        wp_auto
        wp_apply wp_ms (W64 20) (by word) as %x -
        wp_apply wp_Sleep
        wp_for_post
        iframe
      · subst Herr
        wp_auto
        wp_for_post
        iapply HΦ
        iframe
        iexact Hring
  · -- node 0: a new ring
    wp_apply wp_Config v d i a ha as %c ⟨%cv, Hc, %Hcv⟩
    · iframe #
    wp_apply wp_Create (chord_dist.isDeplVnode d) c cv t hfips Hcv.2 (by rw [Hcv.1]; exact hown)
      htb $$ [Hc Htok] as %r %err ⟨Htok, %Herr, #Hring⟩
    · iframe
      iframe #
    iapply HΦ
    iframe
    iexact Hring

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial
