/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/readWALNames.lean`.
-/
module

public import Spec.fmt.ErrorfWraps
public import Proof.errors.ErrReadable
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.readWALNames
public import Spec.fmt.ErrorfErrs
public import Spec.fmt.ErrorfErrsTerm
public import Proof.errors.ErrTree

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs

/-- The index form of sortedness (`fileutil.ReadDirOut`'s) is `Pairwise`. -/
theorem pairwise_of_idx {R : GoString → GoString → Prop} {l : List GoString}
    (h : ∀ (i j : Nat) (xi xj : GoString), l[i]? = some xi → l[j]? = some xj → i < j → R xi xj) :
    l.Pairwise R := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact h i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij

/-- **`readWALNames`' result** from `ReadDir`'s and `checkWALNames`'. -/
theorem walNamesOut_of {N : NameSet} {h : NamesH} {names rs ws : List GoString}
    (hok : ∀ b ∈ names, NameOk b) (hex : ∀ b, N.Mem b → ((h.cur !! b).isSome ↔ b ∈ names))
    (hcnt : ∀ b, N.Mem b → names.count b ≤ 1) (hout : fileutil.ReadDirOut names (fileutil.optsExt []) rs)
    (hsel : WalNamesSel rs ws) (hne : ws ≠ []) : WalNamesOut N h ws := by
  obtain ⟨srt, hperm, hsrt, hrs⟩ := hout
  have hrs' : rs = srt := by rw [hrs]; simp [fileutil.optsExt]
  subst hrs'
  obtain ⟨hsub, hmay, hall⟩ := hsel
  have hmem : ∀ b ∈ ws, b ∈ names := fun b hb => hperm.mem_iff.2 (hsub.subset hb)
  refine ⟨hne, (pairwise_of_idx hsrt).sublist hsub, fun b hb => ⟨hok b (hmem b hb), hmay b hb⟩,
    fun b hN hb => (hex b hN).2 (hmem b hb), fun b hN hs hp => hall b (hperm.mem_iff.1 ((hex b hN).1 hs)) hp,
    fun b hN => ?_⟩
  exact Nat.le_trans (hsub.count_le b) (by rw [← hperm.count_eq]; exact hcnt b hN)

/-- **No name of the directory parses** when `checkWALNames` kept none (`readWALNames`' `ErrFileNotFound`). -/
theorem walNames_none_of {N : NameSet} {h : NamesH} {names rs : List GoString}
    (hex : ∀ b, N.Mem b → ((h.cur !! b).isSome ↔ b ∈ names))
    (hout : fileutil.ReadDirOut names (fileutil.optsExt []) rs) (hsel : WalNamesSel rs []) :
    ∀ b, N.Mem b → (h.cur !! b).isSome → ¬ walNameParses b := by
  obtain ⟨srt, hperm, -, hrs⟩ := hout
  have hrs' : rs = srt := by rw [hrs]; simp [fileutil.optsExt]
  subst hrs'
  intro b hN hs hp
  have := hsel.2.2 b (hperm.mem_iff.1 ((hex b hN).1 hs)) hp
  simp at this

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- `spec`, and a program can read the error (`errReadable`; p2-su-err, 2026-12-24). -/
theorem go_etcd_io.etcd.server.v3.storage.wal.readWALNames.wp_proofRd
    (HRead : go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.specRd (GF := GF) (hG := hG))
    (HCheck : go_etcd_io.etcd.server.v3.storage.wal.checkWALNames.spec (GF := GF) (hG := hG))
    (HErrorf : fmt.ErrorfWraps.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.readWALNames.specRd (GF := GF) (hG := hG) := by
  intro lg d R j dq qc N dqn h
  wp_start as ⟨#Hlg, #Hos, #Hsi, Hp, Hperm, Hn⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hi : (wal.walInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  ihave Hfnf := wal.walInit_ErrFileNotFound $$ Hi
  ihave #Herrs_Hfnf : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Hfv := Hfnf
  ihave #Hfnf_ok := wal.errVar_ok _ $$ Herrs_Hfnf Hfnf
  icases Hfnf_ok with ⟨%efnf, #Hfnf, #Hfok, #Hfterm, -⟩
  wp_auto
  wp_apply HRead d slice.nil [] [] (DFrac.own 1) R j dq qc N dqn h rfl $$ [Hp Hperm Hn]
    as %r %err ⟨Hp, Hperm, Hn, -, Hr⟩
  · isplitl []
    · iexact Hos
    isplitl []
    · iexact Hsi
    isplitl []
    · iPkgInit
    iframe
    isplitl []
    · iapply ownSlice_nil
    try simp only [BigSepL.bigSepL_nil]
    iempintro
  icases Hr with (⟨%names, %rs, ⟨%herr, %hok, %hex, %hcnt, %hout⟩, Hrs⟩ | ⟨⟨%herr, %hfs⟩, #Herr, #Hterm, #Hrd⟩)
  · subst herr
    wp_auto
    wp_apply HCheck lg r rs (DFrac.own 1) $$ [Hrs] as %ws ⟨Hrs, %wl, %hsel, Hws⟩
    · iframe; iexact Hlg
    try wp_auto
    ihave %Hwl := ownSlice_len _ _ _ $$ Hws
    wp_if_destruct
    · have hnil : wl = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp at Hwl Hif
        word
      subst hnil
      try wp_auto
      iapply HΦ
      iframe
      iright
      iexists efnf
      isplitr
      · ipureintro; rfl
      iframe Hfok Hfterm
      isplitl []
      · iapply wal.errVar_readable _ _; iframe Hfv Hfnf
      ipureintro
      exact Or.inr (walNames_none_of hex hout hsel)
    · have hne : wl ≠ [] := by
        intro he; subst he; apply Hif; simp at Hwl; word
      try wp_auto
      iapply HΦ
      iframe
      ileft
      iexists wl
      iframe
      ipureintro
      exact ⟨rfl, walNamesOut_of hok hex hcnt hout hsel hne⟩
  · cases err with
    | nil => exact absurd rfl herr
    | ok ie =>
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_apply HErrorf _ _ [GoInterface.ok ie] [ie] ie ?wf ?ww (by simp) $$ [Hasl] as %err2 ⟨#Herr2, #Hw2⟩
    case wf => errargs_wf
    case ww => wraps_err
    · iframe
      iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => errOk (GF := GF) e)).2
      iapply errOk_of_fmtErrorOkOrNil
      iexact Herr
    try wp_auto
    iapply HΦ
    iframe
    iright
    iexists err2
    isplitr
    · ipureintro; rfl
    isplitl []
    · iexact Herr2
    ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
    · iPkgInit
    isplitl []
    · iapply (errIsTerm_of_tree (GoInterface.ok err2)) $$ Herrs
      iapply errTreeTerm_wrapsTo err2 _; iframe Hw2 Hterm
    isplitl []
    · iapply errReadable_wrapsTo err2 _; iframe Hw2 Herr2 Hrd
    ipureintro
    exact Or.inl hfs

theorem go_etcd_io.etcd.server.v3.storage.wal.readWALNames.wp_proof
    (HRead : go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.specRd (GF := GF) (hG := hG))
    (HCheck : go_etcd_io.etcd.server.v3.storage.wal.checkWALNames.spec (GF := GF) (hG := hG))
    (HErrorf : fmt.ErrorfWraps.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.readWALNames.spec (GF := GF) (hG := hG) := by
  intro lg d R j dq qc N dqn h
  iintro %Φ Hpre HΦ
  wp_apply (go_etcd_io.etcd.server.v3.storage.wal.readWALNames.wp_proofRd HRead HCheck HErrorf lg d R j dq qc N dqn h) $$ Hpre as %r %err ⟨H1, H2, H3, Hr⟩
  iapply HΦ
  iframe H1 H2 H3
  icases Hr with (H | ⟨%e, %h, H1, H2, -, H3⟩)
  · ileft; iexact H
  · iright; iexists e; iframe H1 H2 H3; ipureintro; exact h

end proof

end EtcdGrove
end Perennial
