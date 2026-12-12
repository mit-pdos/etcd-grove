/- Lean-first (no Rocq counterpart).

The proof of `readFrame.spec`, after `lib/remote`'s: the header read whole (`readFull`), its
length (`marshal.ReadInt`) at most `maxFrame` (else `errDecode`), the body read whole.
-/
module

public import Chord.Spec.github_com.armon.go_chord.readFrame
public import Chord.Spec.github_com.armon.go_chord.readFull
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Perennial.Spec.github_com.tchajed.marshal.ReadInt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem readFrame.wp_proof (wp_readFull : readFull.spec (GF := GF) (hG := hG))
    (wp_ReadInt : github_com.tchajed.marshal.ReadInt.spec (GF := GF) (hG := hG)) :
    readFrame.spec (GF := GF) (hG := hG) := by
  intro c cn s a P R eof ed
  wp_start as ⟨#Hc, #Heof, #Hed, Htok⟩
  wp_auto
  wp_apply (wp_slice_make2 (V := w8) (W64 8)) as %h ⟨Hh, -⟩
  · ipureintro; decide
  wp_apply wp_readFull c cn s a P R h _ eof ed $$ [Hh Htok]
    as %err ⟨%got, %bs', Htok, Hh, #Hok, %Hbs⟩
  · iframe Hc Hh Heof Hed Htok
  cases err with
  | ok i =>
    -- the header could not be read
    wp_auto
    iapply HΦ
    iexists got
    iframe Htok Hok
    ileft; ipureintro; intro h; cases h
  | nil =>
  obtain ⟨hl, -, hg⟩ := Hbs
  have hg := hg rfl
  subst hg
  have hg8 : got.length = 8 := by rw [hl]; simp
  rw [← leToU64_le got hg8, ← List.append_nil (u64Le (leToU64 got))]
  wp_auto
  wp_apply wp_ReadInt [] h (DFrac.own 1) (leToU64 got) $$ [Hh] as %h' Hh
  · iexact Hh
  rw [List.append_nil, leToU64_le got hg8]
  wp_if_destruct
  · -- a length beyond `maxFrame`
    icases errDecode_ok $$ Hpkg with ⟨%e, #He, %Hne, #Heok⟩
    wp_auto
    iapply HΦ
    iexists got
    iframe Htok Heok
    ileft; ipureintro; exact Hne
  have hn : uint.Z (leToU64 got) ≤ 2 ^ 20 := by
    have : uint.Z (W64 1048576) = 2 ^ 20 := by decide
    omega
  wp_apply (wp_slice_make2 (V := w8) (leToU64 got)) as %p ⟨Hp, -⟩
  · ipureintro; word
  wp_apply wp_readFull c cn s a P (R ++ got) p _ eof ed $$ [Hp Htok]
    as %err2 ⟨%got2, %bs2, Htok, Hp, #Hok2, %Hbs2⟩
  · iframe Hc Hp Heof Hed Htok
  rw [List.append_assoc]
  cases err2 with
  | ok i =>
    -- the body could not be read
    wp_auto
    iapply HΦ
    iexists got ++ got2
    iframe Htok Hok2
    ileft; ipureintro; intro h; cases h
  | nil =>
  obtain ⟨hl2, -, hg2⟩ := Hbs2
  have hg2 := hg2 rfl
  subst hg2
  wp_auto
  iapply HΦ
  iexists got ++ got2
  iframe Htok
  isplitr
  · iapply errOk_nil
  iright
  iexists got2
  iframe Hp
  ipureintro
  have hl2' : got2.length = uint.nat (leToU64 got) := by rw [hl2]; simp; word
  refine ⟨rfl, ?_, by rw [hl2']; unfold frameMax; word⟩
  rw [frame]
  congr 1
  rw [← leToU64_le got hg8]
  congr 1
  rw [hl2']; word

end proof

end github_com.armon.go_chord

end Perennial
