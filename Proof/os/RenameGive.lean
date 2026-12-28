/-
Proof of `Spec/os/RenameGive.lean` (2026-12-28), from `os.Rename.fileGive_core` (`Proof/os/RenameFileGive.lean`): code
reads the log's bound off its share of the source's claim, then lends the whole share to the caller's update.
-/
module

public import Spec.os.RenameGive
public import GooseLang.Ext.Fs.TreeSharedRoots
public import GooseLang.Ext.Fs.PathAgree
public import Proof.os.RenameFileGive

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
theorem os.Rename.wp_proofGive [os.Assumptions] :
    os.Rename.specGive (GF := GF) (hG := hG) := by
  intro src dst F γ c1 c2 s1 s2 J Qr hpar hsd hc1 hc2
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.fileAtQ, onFs_none hfs]
    iintro %Φ ⟨H, -⟩ HΦ
    iexfalso; iexact H
  · have hcore := @os.Rename.fileGive_core _ _ _ Sx okx hasx _ _ _ GF hG _ _
    simp only [backend.fileAtQ, backend.bPathQ, backend.renamed, backend.fileAtI,
      backend.renStepG, onFs_some hfs, backend.nameAtFQ, backend.nameAtFQJ, backend.renameEntF]
    obtain ⟨Sio, hino, hpS, h1, h2⟩ := nex.ok
    iintro %Φ ⟨Hs, ⟨%i', -, Hd⟩, Hst⟩ HΦ
    icases Hst with (%hn | Hst)
    · rw [hfs] at hn; cases hn
    icases Hs with ⟨%i, ⟨%R, %d, %bs, %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩, Hf⟩
    icases Hd with ⟨%R', %d', %bt, %dq', %qc', %hh, %hp', -, #Hsh', Hp', Hcp', Hn'⟩
    obtain ⟨rfl, hbs, hi, hfs1⟩ := hp
    obtain ⟨rfl, hbt, hi', hft⟩ := hp'
    have hdd : d = d' := by
      rw [Fs.parentOf_child' _ _ hbs, Fs.parentOf_child' _ _ hbt] at hpar
      exact Option.some.inj hpar
    subst hdd
    have hkey : (j, Fs.NameSet.only [bs]) ≠ (J, Fs.NameSet.only [bt]) := by
      intro hk
      have hb : bs = bt := by
        have := congrArg Prod.snd hk
        simp only [Fs.NameSet.only.injEq, List.cons.injEq, and_true] at this
        exact this
      exact hsd (by rw [hb])
    iapply Fs.wp_osSharedAgree (L := hG.goose_localGS) R R' _ rfl CoPset.subseteq_top Φ $$ Hsh Hsh'
    iintro %hR
    subst hR
    icases Fs.osPathS_sameRoot R d bs bt _ j $$ Hp with ⟨Hp, %hsr⟩
    imod (Fs.osPathS_persist R d dq j) $$ Hp with #Hpd
    imod (Fs.osPathS_persist R d dq' J) $$ Hp' with #Hpd'
    ihave %hjJ := Fs.osPathS_agree R d DFrac.discard DFrac.discard j J $$ Hpd Hpd'
    subst J
    -- the call begins after every entry of the source's history: read off code's share before it is lent
    imod Fs.osNames_next R j _ _ h CoPset.subseteq_top $$ Hsh Hn with ⟨Hn, #Hlb1⟩
    have hh2 : c2.half + c2.half = c2 := Qp.half_add_half c2
    have hj2 : ∀ hx, Fs.osNames (L := hG.goose_localGS) j (.only [bt]) (DFrac.own c2) hx ⊣⊢
        Fs.osNames (L := hG.goose_localGS) j (.only [bt]) (DFrac.own c2.half) hx ∗
          Fs.osNames (L := hG.goose_localGS) j (.only [bt]) (DFrac.own c2.half) hx := fun hx => by
      have e := Fs.osNames_frac (L := hG.goose_localGS) j (.only [bt]) c2.half c2.half hx
      rwa [hh2] at e
    icases (hj2 hh).1 $$ Hn' with ⟨Hn2, Hr2⟩
    ihave Hau := Hst $$ %R %d %bs %bt %i %i' %h %hh %(c2.half) [] Hn Hr2 Hf
    · ipureintro; exact ⟨rfl, rfl, hbs, hbt, hi, hi'⟩
    rw [backend.fracRest_plus hc1]
    have hne : Fs.FsNoErrOn (· = Fs.child d bt) := ⟨Sio, hino, h1, h2, fun p _ => hpS p⟩
    wp_apply (hcore d bs d bt j j i (.only [bs]) (.only [bt]) R DFrac.discard DFrac.discard h hh
      c2.half (backend.fracPlus c2.half s2) qc _ hbs hbt (by simp [Fs.NameSet.Mem]) (by simp [Fs.NameSet.Mem]) hkey hi
      (fun J hJ => by rw [hi'] at hJ; cases hJ) (backend.fracRest_half c2 s2 hc2) hsr hne hfs1 hft)
      $$ [$Hinv $Hsh $Hpd $Hcp $Hlb1 $Hn2 $Hau] as ⟨-, -, -, %xs, HQ, #Hlo, Hn2⟩
    obtain ⟨x, s⟩ := xs
    icases HQ $$ [] with ⟨Hr2, HQr⟩
    · ipureintro; rfl
    isimp only [Fs.logOut, Fs.claimOut, renFileEnt] at Hlo Hr2 Hn2
    icases Hlo with ⟨%hlo, Hlg⟩
    ihave Hn2 := (hj2 _).2 $$ [Hn2 Hr2]
    · iframe
    iunfold Fs.osLogged at Hlg
    icases Hlg with ⟨-, #Hent, #Hlb⟩
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iexists i
    isplitl [Hcp' Hn2 HQr]
    · iframe HQr
      iexists R, d, bt, DFrac.discard, qc', _
      iframe Hinv Hsh Hpd Hcp' Hn2
      ipureintro
      refine ⟨rfl, hbt, ?_, hft⟩
      simp only [Fs.NamesH.log]; exact GMap.lookup_insert _ _ _
    · iexists x
      iframe Hlb
      iexists d, bs, bt, j, j, i, hh.cur !! bt, s
      iframe Hent
      ipureintro; exact ⟨rfl, rfl⟩

end proof

end EtcdGrove
end Perennial
