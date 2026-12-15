/- Lean-first (no Rocq counterpart).

The proof of `chordnet.Node.spec` (`Chord/Spec/github_com/armon/go_chord/examples/chordnet/Node.lean`),
over go-chord's cross-package specs and chordnet's own (its callees). A malformed deployment or a bad
index returns at once. Otherwise `d.WF` gives `chordNet (isDeplVnode d)`, so node `i`'s address speaks
the wire (`chordNet_addr` at its vnode 0, a deployment vnode: `ownVnodes_depl`); the transport is
persistent (`isTCP`), the ring too (`isRing`), and the rounds keep one ring at a time: a lookup's
answer is 1 to `n` deployment vnodes (`Ring.Lookup.spec`), so `LookupOk` holds and the panic is
unreachable.
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.Node
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.WellFormed
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.join
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.ms
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.digits
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.LookupOk
public import Chord.Spec.github_com.armon.go_chord.InitTCPTransport
public import Chord.Spec.github_com.armon.go_chord.Ring__Lookup
public import Chord.Spec.github_com.armon.go_chord.Ring__Leave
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

open Classical in
theorem Node.wp_proof
    (wp_InitTCPTransport : InitTCPTransport.spec (GF := GF) (hG := hG))
    (wp_Lookup : Ring.Lookup.spec (GF := GF) (hG := hG))
    (wp_Leave : Ring.Leave.spec (GF := GF) (hG := hG))
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_join : join.spec (GF := GF) (hG := hG))
    (wp_ms : ms.spec (GF := GF) (hG := hG))
    (wp_digits : digits.spec (GF := GF) (hG := hG))
    (wp_LookupOk : LookupOk.spec (GF := GF) (hG := hG))
    (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG)) :
    Node.spec (GF := GF) (hG := hG) := by
  intro d v i hfips htb
  wp_start as ⟨#Hrepr, Htok, #Hnet⟩
  wp_auto
  wp_apply wp_WellFormed v d $$ [Hrepr]
  · iframe #
  by_cases hwf' : ¬ d.WF
  · rw [decide_eq_false hwf']
    wp_auto
    iapply HΦ
    itrivial
  have hwf : d.WF := Classical.not_not.mp hwf'
  rw [decide_eq_true hwf]
  ihave #Hn := Hnet $$ %hwf
  iclear Hnet
  ihave #Hrepr' := Hrepr
  iunfold chord_dist.deployRepr at Hrepr'
  ihave %Hls := ownSlice_len _ _ _ $$ Hrepr'
  wp_auto
  wp_if_destruct
  · iapply HΦ
    itrivial
  have hi : uint.nat i < d.nodes.length := by word
  obtain ⟨a, ha⟩ : ∃ a, d.nodes[uint.nat i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
  have h0 : 0 ≤ sint.Z i := by word
  have hc : sint.Z i < sint.Z v.Nodes'.len := by word
  simp only [h0, hc, and_self, ↓reduceIte]
  have hsk : (sint.Z i).toNat = uint.nat i := by word
  wp_apply (wp_load_slice_index v.Nodes' (sint.Z i) d.nodes DFrac.discard a h0) $$ [] as -
  · iframe #; ipureintro; rw [hsk]; exact ha
  have ham : a ∈ d.nodes := List.mem_of_getElem? ha
  ihave #Haddr : chordAddr (Gg := hG.goose_globalGS) (chord_dist.isDeplVnode d) a $$ []
  · iapply (chordNet_addr (Gg := hG.goose_globalGS) _ ⟨chordId a 0, a⟩
      (chord_dist.ownVnodes_depl d a ham 0 (by decide))) $$ Hn
  wp_apply wp_InitTCPTransport (chord_dist.isDeplVnode d) a _ htb $$ [] as %t %err Hres
  · iframe #
  icases Hres with (%Herr | ⟨%Herr, #Htcp⟩)
  · obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    itrivial
  subst Herr
  wp_auto
  have wp_join' := fun (c : Bool) => wp_join v d i t c hfips hwf hi htb
  simp only [tcpTransportVal] at wp_join'
  wp_apply wp_join' $$ [Htok] as %r ⟨Htok, #Hring⟩
  · iframe
    iframe #
  ihave HI : (∃ (r : Loc), "r" ∷ r_ptr ↦ r ∗ "#Hring" ∷ isRing (chord_dist.isDeplVnode d) r ∗
      "i" ∷ i_ptr ↦ i ∗ "d" ∷ d_ptr ↦ v ∗ "trans" ∷ trans_ptr ↦ t ∗ "Htok" ∷ threadTok : IProp GF) $$ [r i d trans Htok]
  · iexists r
    iframe
    iframe #
  iclear Hring
  wp_for HI
  wp_apply wp_ms (W64 20) (by word) as %x -
  wp_apply wp_Sleep
  wp_join (Q := fun w => iprop(∃ b : Bool, ⌜w = #b⌝ : IProp GF)) at (if: _ then _ else #false) with []
  · wp_if_destruct
    · wp_apply wp_Intn (W64 200) as %x2 %Hx2
      · ipureintro; word
      iexists _
      ipureintro
      rfl
    · iexists false
      ipureintro
      rfl
  iintro ⟨%b, %hv⟩
  subst hv
  wp_auto
  wp_if_destruct
  · -- a lookup round
    wp_apply wp_Intn (W64 8) as %x3 %Hx3
    · ipureintro; word
    wp_apply wp_Intn (W64 1048576) as %x4 %Hx4
    · ipureintro; word
    wp_apply wp_digits as %s -
    wp_apply wp_string_to_bytes as %ks ⟨Hks, -⟩
    wp_apply wp_Lookup (chord_dist.isDeplVnode d) r (W64 1 + x3) ks _ _ hfips $$ [Hks Htok]
      as %sl %err ⟨Hks, Htok, Hres⟩
    · iframe #
      iframe
    icases Hres with (%Herr | ⟨%Herr, %ps, #Hsl, %Hlen, #Hps, #Hsrt⟩)
    · obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
        cases err with
        | nil => exact absurd rfl Herr
        | ok e => exact ⟨e, rfl⟩
      wp_auto
      wp_for_post
      iframe
      iexists r
      iframe
      iframe #
    subst Herr
    wp_auto
    have hn : ps.length ≤ uint.nat (W64 1 + x3) := by word
    wp_apply wp_LookupOk v d (W64 1 + x3) ks _ _ sl ps hfips Hlen.1 hn $$ [Hks] as -
    · iframe Hks
      iframe #
    wp_for_post
    iframe
    iexists r
    iframe
    iframe #
  -- churn: leave, join again through another node
  wp_apply wp_Leave (chord_dist.isDeplVnode d) r $$ [Htok] as %e Htok
  · iframe
    iframe #
  wp_apply (wp_join' false) $$ [Htok] as %r' ⟨Htok, #Hring'⟩
  · iframe
    iframe #
  wp_for_post
  iframe
  iexists r'
  iframe
  iframe #

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial
