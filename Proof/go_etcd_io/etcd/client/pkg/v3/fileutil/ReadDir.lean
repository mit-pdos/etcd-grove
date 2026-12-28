/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/ReadDir.lean`: `ReadDir.wp_proofCore`
(`ReadDirCore.lean`: the options loop, `sort.Strings`, the extension filter) over the shared-mode
directory specs `os.Open.wp_proofDirErrS`, `File.Readdirnames.wp_proofDirS`, `File.Close.wp_proofDirS` (`NsS.lean`).
`sort.Strings`' bound (at most `2^62` names) is `Readdirnames`' (at most `2^44`: its trusted model
assumes Go's `growslice` limit, `TrustedCode/os.lean`, pending the user's review).
-/
module

public import Proof.errors.OsErr
public import Proof.errors.ErrReadable
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDirCore
public import Spec.errors.IsPathErrnoTerm
public import Proof.os.NsSNE

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os.Assumptions] [go.BasicIntoValInj]

/-- `spec`, with the error's errno, never `ENOENT` (`fileutil.ReadDir.specErrno`; p2-su-main, 2026-12-24). -/
theorem fileutil.ReadDir.wp_proofErrno
    (wp_Strings : sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Ext : filepath.Ext.spec (GF := GF) (hG := hG)) :
    fileutil.ReadDir.specErrno (GF := GF) (hG := hG) := by
  intro d sl gs es dqs R j dq qc N F nx cur hF hlen
  iintro %Φ ⟨#Hinv, #Hsi, #Hpkg, Hp, Hperm, Hn, Hsl, #Hgs⟩ HΦ
  let OkN : List GoString → Prop := fun names => (∀ b ∈ names, NameOk b) ∧
    (∀ b, N.Mem b → ((cur b).isSome ↔ b ∈ names)) ∧ (∀ b, N.Mem b → names.count b ≤ 1) ∧
    names.length ≤ 2 ^ 44
  let ErO : GoInterface → IProp GF := fun err => iprop(∃ e : w64, ⌜e ≠ 0 ∧ e ≠ ENOENT⌝ ∗ os.errnoPathErr err e ∗
    ⌜¬ (FsNoErrOn (· = d) ∧ PathFits d)⌝)
  let ErR : GoInterface → IProp GF := fun err => iprop(∃ e : w64, ⌜e ≠ 0 ∧ e ≠ ENOENT⌝ ∗ os.errnoPathErr err e ∗
    ⌜¬ FsNoErrIno⌝)
  have hOk : ∀ names, OkN names → names.length ≤ 2 ^ 62 := fun names h => by
    have := h.2.2.2; omega
  have wpOpen : ∀ Φ : val → IProp GF,
      ⊢ iprop(isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ osPathS R d dq j ∗
          osCallPerm (callKey R d) qc ∗ F) -∗
        (∀ (f : Loc) (err : GoInterface),
          ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd d (DFrac.own 1) ∗
              iprop(os.ownOff f (W64 0) ∗ osDirFdS fd j .idle ∗ osInv) ∗
              iprop(osSharedInv R ∗ F ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc)) ∨
           (⌜err ≠ interface.nil⌝ ∗ ErO err ∗
              iprop(osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ F))) -∗ Φ (PairV #f #err)) -∗
        WP (App (Val (@! os.Open)) (Val #d)) {{ Φ }} := by
    intro Φ
    iintro ⟨#Hosp0, #Hinv, #Hsi, Hp, Hperm, Hn⟩ HΦ
    wp_apply os.Open.wp_proofDirErrS d R j dq qc $$ [Hp Hperm] as %f %err ⟨Hp, Hperm, Hr⟩
    · iframe; (repeat' isplitl []) <;> iassumption
    icases Hr with (⟨%fd, %herr, Hf, Hoff, Hfd⟩ | ⟨%e, %he, #Herr, %hno⟩)
    · iapply HΦ; ileft; iexists fd; iframe
      isplitr
      · ipureintro; exact herr
      isplitl [] <;> iassumption
    · ihave %hne := os.errnoPathErr_ne err e $$ Herr
      iapply HΦ; iright; iframe
      isplitr
      · ipureintro; exact hne
      iexists e; iframe Herr; ipureintro; exact ⟨⟨he.1, he.2.2⟩, hno⟩
  have wpRead : ∀ (f : Loc) (fd n : w64) (Φ : val → IProp GF), ⊢ ⌜sint.Z n ≤ 0⌝ -∗
      os.ownFile f fd d (DFrac.own 1) -∗ iprop(os.ownOff f (W64 0) ∗ osDirFdS fd j .idle ∗ osInv) -∗
      iprop(osSharedInv R ∗ F ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc) -∗
      (∀ (r : GoSlice) (err : GoInterface), os.ownFile f fd d (DFrac.own 1) -∗
        iprop(osInv ∗ ∃ ph, osDirFdS fd j ph) -∗
        iprop(osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ F) -∗
        ((∃ names : List GoString, ⌜err = interface.nil ∧ OkN names⌝ ∗ r ↦* names) ∨
         (⌜err ≠ interface.nil⌝ ∗ ErR err)) -∗ Φ (PairV #r #err)) -∗
      WP (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Readdirnames")) (Val #n))
        {{ Φ }} := by
    intro f fd n Φ
    iintro %hn Hf ⟨Hoff, Hfd, #Hinv⟩ ⟨#Hsi, Hn, Hp, Hperm⟩ HΦ
    wp_apply os.File.Readdirnames.wp_proofDirKnownS f fd d (DFrac.own 1) R dq j N F nx cur hF n hn
      $$ [Hf Hoff Hfd Hn Hp] as %r %err ⟨Hf, Hn, Hp, Hr⟩
    · iframe; isplitl [] <;> iassumption
    icases Hr with (⟨%names, %hr, Hr, Hfd⟩ | ⟨⟨%e, %he, #Herr, %hno⟩, %r0, %rs, Hfd⟩)
    · obtain ⟨herr, h1, h2, h3, h4⟩ := hr
      iapply HΦ $$ Hf [Hfd] [Hp Hperm Hn]
      · isplitl []
        · iassumption
        iexists _; iexact Hfd
      · iframe
      ileft; iexists names; iframe; ipureintro; exact ⟨herr, h1, h2, h3, h4⟩
    · ihave %hne := os.errnoPathErr_ne err e $$ Herr
      iapply HΦ $$ Hf [Hfd] [Hp Hperm Hn]
      · isplitl []
        · iassumption
        iexists _; iexact Hfd
      · iframe
      iright
      isplitr
      · ipureintro; exact hne
      iexists e; iframe Herr; ipureintro; exact ⟨he, hno⟩
  have wpClose : ∀ (f : Loc) (fd : w64) (Φ : val → IProp GF),
      ⊢ os.ownFile f fd d (DFrac.own 1) -∗ iprop(osInv ∗ ∃ ph, osDirFdS fd j ph) -∗
        (∀ err : GoInterface, Φ #err) -∗
        WP (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #())) {{ Φ }} := by
    intro f fd Φ
    iintro Hf ⟨#Hinv, %ph, Hfd⟩ HΦ
    wp_apply os.File.Close.wp_proofDirS f fd d j ph $$ [Hf Hfd] as %err -
    · iframe; iassumption
    iapply HΦ
  wp_apply (fileutil.ReadDir.wp_proofCore wp_Strings wp_Ext d sl gs es dqs _ _ _ _ _ OkN ErO ErR hlen hOk
    wpOpen wpRead wpClose) $$ [Hp Hperm Hn Hsl] as %r %err ⟨Hsl, ⟨Hp, Hperm, Hn⟩, Hr⟩
  · ihave #Hosp1 : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
    · iPkgInit
    iframe
    (repeat' isplitl []) <;> iassumption
  iapply HΦ
  iframe
  icases Hr with (⟨%names, %rs, %hr, Hr⟩ | ⟨%herr, Herr⟩)
  · obtain ⟨herr, ⟨h1, h2, h3, -⟩, hout⟩ := hr
    ileft; iexists names, rs; iframe; ipureintro; exact ⟨herr, h1, h2, h3, hout⟩
  · iright
    icases Herr with (⟨%e, %he, #Herr, %hno⟩ | ⟨%e, %he, #Herr, %hno⟩)
    · iexists e; iframe Herr; ipureintro; exact ⟨he.1, he.2, fun ⟨h1, h2, _⟩ => hno ⟨h1, h2⟩⟩
    · iexists e; iframe Herr; ipureintro; exact ⟨he.1, he.2, fun ⟨_, _, h3⟩ => hno h3⟩

/-- `spec`, and a program can read the error (`errReadable`; p2-su-err, 2026-12-24). -/
theorem go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.wp_proofRd
    (wp_Strings : sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Ext : filepath.Ext.spec (GF := GF) (hG := hG))
    (wp_Term : errors.IsPathErrnoTerm.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.specRd (GF := GF) (hG := hG) := by
  intro d sl gs es dqs R j dq qc N dqn h hl
  iintro %Φ ⟨#Hinv, #Hsi, #Hpkg, Hpre⟩ HΦ
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  ihave #Hosp : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  wp_apply (fileutil.ReadDir.wp_proofErrno wp_Strings wp_Ext d sl gs es dqs R j dq qc N _ _ _
    (os.namesKnown_of_claim j N dqn h) hl) $$ [Hpre] as %r %err ⟨H1, H2, H3, H4, Hr⟩
  · iframe Hpre; iframe #
  iapply HΦ
  iframe H1 H2 H3 H4
  icases Hr with (H | ⟨%e, %he, #Herr⟩)
  · ileft; iexact H
  · iright
    ihave %hne := os.errnoPathErr_ne err e $$ Herr
    isplitr
    · ipureintro; exact ⟨hne, he.2.2⟩
    isplitl []
    · iapply (os.errnoPathErr_fmtErrorOkOrNil err e he.1) $$ Hsys Herr
    isplitl []
    · iapply (wp_Term err e he.1) $$ Hosp Herr
    · iapply (errnoPathErr_osErr errReadable err e he.1) $$ Hsys Herr

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.wp_proof
    (wp_Strings : sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Ext : filepath.Ext.spec (GF := GF) (hG := hG))
    (wp_Term : errors.IsPathErrnoTerm.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.spec (GF := GF) (hG := hG) := by
  intro d sl gs es dqs R j dq qc N dqn h hl
  iintro %Φ Hpre HΦ
  wp_apply (go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.wp_proofRd wp_Strings wp_Ext wp_Term d sl gs es dqs R j dq qc N dqn h hl) $$ Hpre as %r %err ⟨H1, H2, H3, H4, Hr⟩
  iapply HΦ
  iframe H1 H2 H3 H4
  icases Hr with (H | ⟨%h, H1, H2, -⟩)
  · ileft; iexact H
  · iright; iframe H1 H2; ipureintro; exact h

end proof

end EtcdGrove
end Perennial
