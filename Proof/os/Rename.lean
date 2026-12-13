/-
Proof of `Spec/os/Rename.lean` (S5, 2026-11-18; until then an axiom, D22 S-f, 2026-10-19):
`os.Rename` of a file `fileAt src D` onto the name of an open database's file (`bPath γ dst`), from
the model's rename in the tree's shared mode (`os.Rename.fileSnc_core`, `Proof/os/RenameFileCore.lean`; until
B4-R R4 point 3 the private whole-claims `rename_fileNE`), at `theFs` (whose `FsNoErrAll` covers every path, so
the call returns no error), each claim split in halves, one lent to the caller's update (`renStep`). The two claims come with their own shared invariants; the two
agree on the roots at the call's first step (`Fs.wp_osSharedAgree`), and are of distinct keys, being
both whole (`osNames`' validity).
-/
module

public import Spec.os.Rename
public import Spec.os.RenameS
public import GooseLang.Ext.Fs.NoErrSpecsRename
public import GooseLang.Ext.Fs.TreeSharedRoots
public import GooseLang.Ext.Fs.PathAgree
public import Proof.os.ForLoeb
public import Proof.os.RenameFileCore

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


open Fs in
/-- Two whole claims are of distinct keys. -/
theorem osNames_keys_ne [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (j j' : Ino) (b b' : GoString)
    (h h' : NamesH) :
    osNames (L := hG.goose_localGS) j (.only [b]) (DFrac.own 1) h ∗
      osNames (L := hG.goose_localGS) j' (.only [b']) (DFrac.own 1) h' ⊢
      ⌜(j, NameSet.only [b]) ≠ (j', NameSet.only [b'])⌝ ∗
      osNames (L := hG.goose_localGS) j (.only [b]) (DFrac.own 1) h ∗
      osNames (L := hG.goose_localGS) j' (.only [b']) (DFrac.own 1) h' := by
  by_cases hk : (j, NameSet.only [b]) = (j', NameSet.only [b'])
  · obtain ⟨rfl, hN⟩ := Prod.mk.inj hk
    rw [← hN]
    have hne : NameSet.only [b] ≠ .only [] := by simp
    rw [osNames_of_ne _ _ hne, osNames_of_ne _ _ hne]
    iintro ⟨H1, H2⟩
    icases gElem_valid_2 _ _ _ _ _ _ _ $$ H1 H2 with %hv
    exact absurd hv.1 (dfrac_own_one_op_invalid _)
  · iintro ⟨H1, H2⟩
    iframe H1 H2
    ipureintro; exact hk

/-- See the file header. -/
theorem os.Rename.wp_proof [os.Assumptions] :
    os.Rename.spec (GF := GF) (hG := hG) := by
  intro src dst F γ c1 c2 s1 s2 J Qr hpar hsd hc1 hc2
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.fileAtQ, onFs_none hfs]
    iintro %Φ ⟨H, -⟩ HΦ
    iexfalso; iexact H
  · have hcore := @os.Rename.fileSnc_core _ _ _ Sx okx hasx _ _ _ GF hG _ _
    simp only [backend.fileAtQ, backend.bPathQ, backend.fileFreeQ, backend.renamed, backend.fileAtI,
      backend.renStep, onFs_some hfs, backend.nameAtFQ, backend.nameAtFQJ, backend.fileFreeFQ, backend.renameEntF]
    obtain ⟨Sio, hino, hpS, h1, h2⟩ := nex.ok
    iintro %Φ ⟨Hs, ⟨%i', #Hino, Hd⟩, Hst⟩ HΦ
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
    -- ((F)) the two names are distinct, so are the claims' keys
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
    -- ((a′), #92 H7-lend 2026-12-09) the two claims' directories are one: their paths name the common parent `d`
    imod (Fs.osPathS_persist R d dq j) $$ Hp with #Hpd
    imod (Fs.osPathS_persist R d dq' J) $$ Hp' with #Hpd'
    ihave %hjJ := Fs.osPathS_agree R d DFrac.discard DFrac.discard j J $$ Hpd Hpd'
    subst J
    -- framing the persistent `Hpd` frames both paths of the call (one directory now); `Hpd'` is the same
    -- code's fractions split in halves: one half lent to the caller's update, which adds its shares
    have hh1 : c1.half + c1.half = c1 := Qp.half_add_half c1
    have hh2 : c2.half + c2.half = c2 := Qp.half_add_half c2
    have hj1 : ∀ hx, Fs.osNames (L := hG.goose_localGS) j (.only [bs]) (DFrac.own c1) hx ⊣⊢
        Fs.osNames (L := hG.goose_localGS) j (.only [bs]) (DFrac.own c1.half) hx ∗
          Fs.osNames (L := hG.goose_localGS) j (.only [bs]) (DFrac.own c1.half) hx := fun hx => by
      have e := Fs.osNames_frac (L := hG.goose_localGS) j (.only [bs]) c1.half c1.half hx
      rwa [hh1] at e
    have hj2 : ∀ hx, Fs.osNames (L := hG.goose_localGS) j (.only [bt]) (DFrac.own c2) hx ⊣⊢
        Fs.osNames (L := hG.goose_localGS) j (.only [bt]) (DFrac.own c2.half) hx ∗
          Fs.osNames (L := hG.goose_localGS) j (.only [bt]) (DFrac.own c2.half) hx := fun hx => by
      have e := Fs.osNames_frac (L := hG.goose_localGS) j (.only [bt]) c2.half c2.half hx
      rwa [hh2] at e
    icases (hj1 h).1 $$ Hn with ⟨Hn1, Hr1⟩
    icases (hj2 hh).1 $$ Hn' with ⟨Hn2, Hr2⟩
    -- ((a)) the file part passed to the caller's update
    ihave Hau := Hst $$ %R %d %bs %bt %i %i' %h %hh %(c1.half) %(c2.half) [] Hino Hr1 Hr2 Hf
    · ipureintro; exact ⟨rfl, rfl, hbs, hbt, hi, hi'⟩
    have hne : Fs.FsNoErrOn (· = Fs.child d bt) := ⟨Sio, hino, h1, h2, fun p _ => hpS p⟩
    wp_apply (hcore d bs d bt j j i (.only [bs]) (.only [bt]) R DFrac.discard DFrac.discard h hh c1.half (backend.fracPlus c1.half s1)
      c2.half (backend.fracPlus c2.half s2) qc _ hbs hbt (by simp [Fs.NameSet.Mem]) (by simp [Fs.NameSet.Mem]) hkey hi
      (fun J hJ => by rw [hi'] at hJ; cases hJ) (backend.fracRest_half c1 s1 hc1) (backend.fracRest_half c2 s2 hc2) hsr)
      $$ [$Hinv $Hsh $Hpd $Hcp $Hn1 $Hn2 $Hau] as %err ⟨Hp, Hp', Hcp, %o, %ho, HQ, Hout⟩
    have herr : err = interface.nil :=
      Classical.byContradiction fun hc => ho.2 hc ⟨hne, hfs1, hft⟩
    subst herr
    obtain ⟨⟨x, s⟩, rfl⟩ := Option.isSome_iff_exists.1 (ho.1 rfl)
    icases HQ with ⟨Hro, HQr⟩
    ihave HQr := HQr $$ []
    · ipureintro; rfl
    isimp only [renFileOut, Fs.logOut, Fs.claimOut, renFileEnt] at Hro Hout
    icases Hro with ⟨-, Hr1, Hr2⟩
    icases Hout with ⟨⟨%hlo, Hlg⟩, Hn1, Hn2⟩
    ihave Hn1 := (hj1 _).2 $$ [Hn1 Hr1]
    · iframe
    ihave Hn2 := (hj2 _).2 $$ [Hn2 Hr2]
    · iframe
    iunfold Fs.osLogged at Hlg
    icases Hlg with ⟨-, #Hent, #Hlb⟩
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iexists i
    isplitl [Hp' Hcp' Hn2 HQr]
    · iframe HQr
      iexists R, d, bt, DFrac.discard, qc', _
      iframe Hinv Hsh Hp' Hcp' Hn2
      ipureintro
      refine ⟨rfl, hbt, ?_, hft⟩
      simp only [Fs.NamesH.log]; exact GMap.lookup_insert _ _ _
    isplitl [Hp Hcp Hn1]
    · iexists R, d, bs, DFrac.discard, j, qc, _
      iframe Hinv Hsh Hp Hcp Hn1
      ipureintro
      refine ⟨rfl, hbs, ?_, hfs1⟩
      simp only [Fs.NamesH.log]; exact GMap.lookup_delete _ _
    · iexists x
      iframe Hlb
      iexists d, bs, bt, j, j, i, hh.cur !! bt, s
      iframe Hent
      ipureintro; exact ⟨rfl, rfl⟩

end proof

end EtcdGrove
end Perennial
