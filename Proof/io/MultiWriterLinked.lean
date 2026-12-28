/-
**`io.MultiWriter.spec` (`Spec/io/MultiWriter.lean`) from Perennial's proof over the translated `io`** (`io.wp_MultiWriter`,
`Perennial/Proof/io/Link.lean`; p2-mainlibs, 2026-12-28). Perennial's spec takes each argument as an `io.WriterArg` (a writer that is not a
`*multiWriter`, or a `*multiWriter` with its writers) and returns a fresh `*multiWriter` it owns in full; this repository's says only that each
argument, and the result, is a writer `io.writerArgOk` accepts. So the arguments' `io.writerArgOk` become `io.WriterArg`s (a readable
`*multiWriter` at the fraction `discard`), and the result's fields are made read-only for good. Linking tier (it applies a `Link`'s result).
-/
module

public import Spec.io.MultiWriter
public import Perennial.Proof.io.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The arguments `io.writerArgOk` accepts, as Perennial's `io.WriterArg`s.** -/
theorem io.writerArgs_of_ok (ws : List GoInterface) :
    ([∗list] w ∈ ws, io.writerArgOk (GF := GF) w) ⊢
      ∃ args : List _root_.Perennial.io.WriterArg, ⌜args.map _root_.Perennial.io.WriterArg.iface = ws⌝ ∗
        [∗list] a ∈ args, a.own (GF := GF) := by
  induction ws with
  | nil =>
    iintro -
    iexists []
    isplitr
    · ipureintro; rfl
    · iapply BigSepL.bigSepL_nil.2; ipureintro; trivial
  | cons w ws ih =>
    iintro Hws
    icases BigSepL.bigSepL_cons.1 $$ Hws with ⟨Hw, Hws⟩
    icases ih $$ Hws with ⟨%args, %h, Hargs⟩
    unfold io.writerArgOk
    icases Hw with (%hw | ⟨%l, %sl, %ws', %hw, #Hf, #Hs⟩)
    · iexists (.leaf w :: args)
      isplitr
      · ipureintro; simp only [List.map_cons, _root_.Perennial.io.WriterArg.iface, h]
      iapply BigSepL.bigSepL_cons.2
      iframe Hargs
      rw [_root_.Perennial.io.WriterArg.own_leaf]
      ipureintro; exact hw
    · iexists (.multi l DFrac.discard ws' :: args)
      isplitr
      · ipureintro; simp only [List.map_cons, _root_.Perennial.io.WriterArg.iface, h, hw]
      iapply BigSepL.bigSepL_cons.2
      iframe Hargs
      rw [_root_.Perennial.io.WriterArg.own_multi]
      unfold _root_.Perennial.io.ownMultiWriter
      iexists sl
      iframe Hf Hs

variable [package_sem : _root_.Perennial.io.Assumptions]

/-- `io.MultiWriter.spec`, from Perennial's `io.wp_MultiWriter` (see the file header). -/
theorem io.MultiWriter.spec_holds : io.MultiWriter.spec (GF := GF) (hG := hG) := by
  intro sl dq ws
  iintro %Φ ⟨Hsl, Hws⟩ HΦ
  icases io.writerArgs_of_ok ws $$ Hws with ⟨%args, %h, Hargs⟩
  subst h
  iapply wp_fupd
  wp_apply (_root_.Perennial.io.wp_MultiWriter sl dq args) $$ [Hsl Hargs] as %l ⟨Hsl, -, Hmw⟩
  · iframe Hsl Hargs
  unfold _root_.Perennial.io.ownMultiWriter
  icases Hmw with ⟨%sl', Hf, Hs⟩
  ipersist Hf
  ipersist Hs
  imodintro
  iapply HΦ
  iframe Hsl
  unfold io.writerArgOk
  iright
  iexists l, sl', _
  isplitr
  · ipureintro; rfl
  iframe Hf Hs

end linked

end EtcdGrove
end Perennial
