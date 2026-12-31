/-
Proof of `Spec/io/MultiReader.lean` (rafthttp stage 7d, 2026-10-24, D42; an axiom until 2026-12-28),
from Perennial's `io.MultiReader` of a `*bytes.Buffer` and a reader (`bytes.wp_MultiReader_buffer`).
-/
module

public import Spec.io.MultiReader
public import Perennial.Proof.bytes.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- What an error of the `*multiReader` that is not `io.EOF` says: `rc` returned it. -/
theorem io.mrErr_buffer_other (l : Loc) (pre : List w8) (rc : _root_.Perennial.io.ReaderC GF)
    (eof err : GoInterface) (r : List w8) (h : err ≠ eof) :
    _root_.Perennial.io.mrErr [_root_.Perennial.bytes.bufferReaderC l pre eof, rc] eof r err ⊢
      ∃ t, □ rc.E t err := by
  unfold _root_.Perennial.io.mrErr
  iintro (⟨%done, %c, %rem, %cur, %hc, -, #HE⟩ | ⟨%done, %hc, -⟩)
  · obtain ⟨-, hcs, -⟩ := hc
    rcases done with _ | ⟨d1, _ | ⟨d2, done⟩⟩
    · simp only [List.map_nil, List.nil_append, List.cons.injEq] at hcs
      obtain ⟨h1, -⟩ := hcs
      subst h1
      simp only [_root_.Perennial.bytes.bufferReadErr]
      icases HE with %hd
      exact absurd hd.2 h
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at hcs
      obtain ⟨-, h2, -⟩ := hcs
      subst h2
      iexists cur; iexact HE
    · simp at hcs
  · exact absurd hc.1 h

theorem io.MultiReader.wp_proof [_root_.Perennial.bytes.Assumptions] :
    io.MultiReader.spec (GF := GF) (hG := hG) := by
  intro sl dq b pre rc Φ E
  iintro %Ψ ⟨#Hinit, Hsl, Hb, Hs⟩ HΨ
  iunfold backend.readerStreams at Hs
  iunfold io.streams at Hs
  icases Hs with ⟨%ri, %S, %e, %hri, #He, #Hok, HS⟩
  obtain ⟨rfl, hty⟩ := hri
  simp only [bufferM.ownBuffer_eq]
  -- `io.EOF` is not nil
  ihave #HEOF := _root_.Perennial.io.eof_of_init $$ Hinit
  iunfold _root_.Perennial.errors.newVar at HEOF
  icases HEOF with ⟨%x, #Hg, -, -⟩
  icombine He Hg gives %hx
  have hne : e ≠ GoInterface.nil := by rw [hx]; simp [interface.mkOk]
  iclear Hg
  let c : _root_.Perennial.io.ReaderC GF := ⟨ri, S,
    fun bs err => iprop((⌜err = e⌝ ∗ ⌜Φ bs⌝) ∨ (⌜err ≠ e⌝ ∗ E err))⟩
  wp_apply (_root_.Perennial.bytes.wp_MultiReader_buffer _root_.Perennial.io.scratchOut
    _root_.Perennial.io.scratchOut_law
    (fun xs ys c hl hk => _root_.Perennial.io.keepOut_scratchOut xs ys c hl hk)
    sl dq b pre c e hty) $$ [$Hinit $He $Hsl $Hb $Hok $HS] as %m ⟨-, #Hm, Hst⟩
  iapply HΨ
  unfold http.streamReads
  iexists _, e
  unfold http.ioEOF
  iframe He Hst
  isplitr
  · unfold http.streamReaderOk
    iexists _
    isplitr
    · ipureintro; rfl
    iintro !> %r %p %xs %Ξ !> ⟨Hst, Hp, -⟩ HΞ
    iunfold _root_.Perennial.io.readerOkOut at Hm
    iapply Hm $$ %r %p %xs [$Hst $Hp]
    inext
    iintro %n %err ⟨%ys, %d, %hy, Hp, Hst, #Herr, -⟩
    obtain ⟨hn, hl, ⟨zs, rfl⟩, hlen⟩ := hy
    icases _root_.Perennial.bytes.mrState_buffer_prefix m b pre c e (r ++ ys) $$ Hst with ⟨%hpre, Hst⟩
    ihave #Hev : (⌜err = e → ∃ t, r ++ ys = pre ++ t ∧ Φ t⌝ ∗
        □ (⌜err = GoInterface.nil ∨ err = e⌝ ∨ E err) : IProp GF) $$ []
    · iunfold _root_.Perennial.io.errAt at Herr
      icases Herr with (%hnil | #Herr)
      · isplitr
        · ipureintro; intro h; exact absurd (h.symm.trans hnil) hne
        · imodintro; ileft; ipureintro; exact Or.inl hnil
      by_cases h : err = e
      · subst h
        icases _root_.Perennial.bytes.mrErr_buffer_eof b pre c err (r ++ ys) $$ Herr with ⟨%t, %ht, #HE⟩
        icases HE with (⟨-, %hΦ⟩ | ⟨%hn', -⟩)
        · isplitr
          · ipureintro; intro _; exact ⟨t, ht, hΦ⟩
          · imodintro; ileft; ipureintro; exact Or.inr rfl
        · exact absurd rfl hn'
      · icases io.mrErr_buffer_other b pre c e err (r ++ ys) h $$ Herr with ⟨%t, #HE⟩
        isplitr
        · ipureintro; intro h'; exact absurd h' h
        imodintro
        icases HE with (⟨%h', -⟩ | ⟨-, HE⟩)
        · exact absurd h' h
        · iright; iexact HE
    icases Hev with ⟨%hΦ, #HE⟩
    iapply HΞ
    iexists ys, zs
    iframe Hp Hst HE
    ipureintro
    rw [List.length_append] at hlen
    exact ⟨by word, by omega, hpre, hΦ⟩
  · ipureintro
    refine ⟨Or.inl List.nil_prefix, fun a a' h => ?_⟩
    rcases h with h | h
    · exact Or.inl ((List.prefix_append a a').trans h)
    · exact List.prefix_or_prefix_of_prefix (List.prefix_append a a') h

end proof

end EtcdGrove
end Perennial
