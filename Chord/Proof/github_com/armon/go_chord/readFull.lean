/- Lean-first (no Rocq counterpart).

The proof of `readFull.spec`, after `lib/remote`'s `readFull` (which returns what it read on an
error; go-chord's returns the error, before adding the count): a loop over `c.Read(buf[n:])`, each
read's update the law `read_au`; the invariant: the reader has read `got` after `R`, the first `n`
bytes of `buf`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.readFull
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Net.Spec.net.Conn__Read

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

theorem readFull.wp_proof (wp_Read : net.Conn.Read.spec (GF := GF) (hG := hG)) :
    readFull.spec (GF := GF) (hG := hG) := by
  intro c cn s a P R buf bs0 eof ed
  unfold net.isConn
  wp_start as ⟨⟨%t, %la, %ra, %Hct, #Hc⟩, Hbuf, #Heof, #Hed, HP⟩
  subst Hct
  ihave #Hio := net.connAt_io _ _ _ _ _ _ $$ Hc
  ihave #Hpoll := net.connAt_poll _ _ _ _ _ _ $$ Hc
  ihave #Hsys := net.connAt_errnoOk _ _ _ _ _ _ $$ Hc
  ihave %Hedt := net.edTyped_of_poll ed $$ [Hpoll Hed]
  · iframe Hpoll Hed
  icases eof_errOk eof $$ [Hio Heof] with ⟨%Hene, #Heok⟩
  · iframe Hio Heof
  wp_auto
  ihave %Hlen0 := ownSlice_len $$ Hbuf
  ihave %Hwf := ownSlice_wf $$ Hbuf
  ihave HI : (∃ (k : w64) (bsn got : List w8),
      "n" ∷ n_ptr ↦ k ∗ "Hbuf" ∷ buf ↦* bsn ∗ "HP" ∷ recvTokL (Gg := hG.goose_globalGS) cn s P (R ++ got) ∗
      "%Hinv" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z buf.len ∧ bsn.length = bs0.length ∧
        got.length = sint.nat k ∧ bsn.take (sint.nat k) = got⌝ : IProp GF)
      $$ [n Hbuf HP]
  · iexists W64 0, bs0, []
    rw [List.append_nil]
    iframe n Hbuf HP
    ipureintro
    exact ⟨by decide, by word, rfl, rfl, by simp⟩
  wp_for HI
  wp_if_destruct
  · -- the loop body: a read into `buf[k:]`
    obtain ⟨Hk0, Hkl, Hbl, Hgl, Hgt⟩ := Hinv
    rw [ite_eq_left ⟨Hk0, Hkl, Hwf.2⟩]
    icases (ownSlice_split_all k buf _ bsn ⟨Hk0, Hkl⟩).1 $$ Hbuf with ⟨Hb1, Hb2⟩
    wp_auto
    wp_apply wp_Read t cn s a la ra (slice.slice buf w8 k buf.len) (bsn.drop (sint.nat k)) eof ed
        (fun r => iprop(recvTokL (Gg := hG.goose_globalGS) cn s P (R ++ (got ++ r.got)) ∗
          ⌜r.got.length ≤ (slice.slice buf w8 k buf.len).len.toNat ∧
            (r = .bytes [] → (slice.slice buf w8 k buf.len).len.toNat = 0)⌝)) $$ [Hb2 HP]
      as %k' %err ⟨%r, %bs', ⟨HP, %Hrl0⟩, Hb2, %Hout, HE⟩
    · (try iframe Hio); (try iframe Hpoll); iframe Hc Hb2 Heof Hed
      imod read_au cn s P (R ++ got) ((slice.slice buf w8 k buf.len).len.toNat) $$ HP
        with ⟨%st, %d, HE, HD, Hcl⟩
      imodintro
      iexists st, d
      iframe HE HD
      iintro %r %d' %Hrd HE HD
      imod Hcl $$ %r %d' %Hrd HE HD with ⟨HP, -⟩
      imodintro
      rw [← List.append_assoc]
      iframe HP
      ipureintro
      exact readOutcome_got_le Hrd
    have hdl : (bsn.drop (sint.nat k)).length = sint.nat buf.len - sint.nat k := by
      rw [List.length_drop, Hbl, Hlen0.1]
    have hsl : (slice.slice buf w8 k buf.len).len = buf.len - k := rfl
    have hlenk : BitVec.toNat (buf.len - k) = sint.nat buf.len - sint.nat k := by word
    obtain ⟨Hrl, Hr0⟩ := Hrl0
    rw [hsl, hlenk] at Hrl Hr0
    cases r with
    | bytes bs =>
      obtain ⟨hk', rfl⟩ := Hout
      simp only [net.ReadErr]
      icases HE with %Herr
      subst Herr
      simp only [ReadRes.got] at Hrl
      rw [show (ReadRes.bytes bs).got = bs from rfl]
      have hb1 : 1 ≤ bs.length := by
        rcases bs with _ | ⟨b, bs⟩
        · have := Hr0 rfl; word
        · simp
      have hbl : bs.length ≤ (bsn.drop (sint.nat k)).length := by rw [hdl]; omega
      have hk'' : sint.nat k' = bs.length := by rw [hk']; omega
      have hkk : sint.nat (k + k') = sint.nat k + bs.length := by
        have : sint.nat k + sint.nat k' ≤ sint.nat buf.len := by rw [hk'']; word
        have : 1 ≤ sint.nat k' := by rw [hk'']; exact hb1
        rw [← hk'']; word
      rw [List.take_of_length_le hbl]
      wp_auto
      wp_for_post
      iframe
      iexists (k + k'), (bsn.take (sint.nat k) ++ (bs ++ (bsn.drop (sint.nat k)).drop bs.length)),
        got ++ bs
      ihave Hbuf := buf_rejoin buf k _ _ (by simp; word) ⟨Hk0, Hkl⟩ $$ Hb1 Hb2
      iframe n Hbuf HP
      ipureintro
      have hlt : (bsn.take (sint.nat k)).length = sint.nat k := by simp; omega
      refine ⟨by word, by word, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_take, List.length_drop]; omega
      · simp only [List.length_append, Hgl, hkk]
      · rw [hkk, List.take_append, hlt, show sint.nat k + bs.length - sint.nat k = bs.length by omega,
          List.take_append, List.take_length, Nat.sub_self, List.take_zero, List.append_nil,
          List.take_of_length_le (show (bsn.take (sint.nat k)).length ≤ sint.nat k + bs.length
            by rw [hlt]; omega), Hgt]
    | eof =>
      obtain ⟨rfl, rfl⟩ := Hout
      simp only [net.ReadErr]
      icases HE with %Herr
      subst Herr
      rw [show ReadRes.got _ = [] from rfl, List.append_nil]
      ihave Hbuf := buf_rejoin buf k _ _ (by simp; word) ⟨Hk0, Hkl⟩ $$ Hb1 Hb2
      rw [List.take_append_drop]
      cases err with
      | nil => exact absurd rfl Hene
      | ok i =>
      wp_auto
      wp_for_post
      iapply HΦ
      iexists got, bsn
      iframe HP Hbuf Heok
      ipureintro
      refine ⟨Hbl, ⟨bsn.drop (sint.nat k), by rw [← Hgt, List.take_append_drop]⟩, ?_⟩
      intro h; exact absurd h Hene
    | err e =>
      obtain ⟨rfl, rfl⟩ := Hout
      simp only [net.ReadErr]
      icases resErr_errOk e _ _ _ _ _ err Hedt $$ [HE Hsys] with ⟨%Hne, #Hok⟩
      · iframe HE Hsys
      rw [show ReadRes.got _ = [] from rfl, List.append_nil]
      ihave Hbuf := buf_rejoin buf k _ _ (by simp; word) ⟨Hk0, Hkl⟩ $$ Hb1 Hb2
      rw [List.take_append_drop]
      cases err with
      | nil => exact absurd rfl Hne
      | ok i =>
      wp_auto
      wp_for_post
      iapply HΦ
      iexists got, bsn
      iframe HP Hbuf Hok
      ipureintro
      refine ⟨Hbl, ⟨bsn.drop (sint.nat k), by rw [← Hgt, List.take_append_drop]⟩, ?_⟩
      intro h; exact absurd h Hne
  · -- the loop ends: `buf` is full
    obtain ⟨Hk0, Hkl, Hbl, Hgl, Hgt⟩ := Hinv
    have hk : sint.Z k = sint.Z buf.len := by omega
    have hkn : sint.nat k = bs0.length := by
      rw [Hlen0.1]; show (sint.Z k).toNat = (sint.Z buf.len).toNat; rw [hk]
    (try wp_auto)
    iapply HΦ
    iexists got, bsn
    iframe HP Hbuf
    isplitr
    · iapply errOk_nil
    ipureintro
    have hg : got = bsn := by rw [← Hgt, List.take_of_length_le (by omega)]
    subst hg
    exact ⟨Hbl, List.prefix_refl _, fun _ => rfl⟩

end proof

end github_com.armon.go_chord

end Perennial
