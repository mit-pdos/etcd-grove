/-
`fileutil.ReadDir(d, opts...)` **with no error**: `ReadDir.wp_core` (`ReadDirCore.lean`) over the
error-free shared-mode directory specs, `os.Open.wp_dirSNEOff` (`NsSNE.lean`, the file system not
failing on `d`, which fits) and `File.Readdirnames.wp_dirSNE` (`ReaddirnamesNE.lean`, on no inode),
so the result is `ReadDir.spec`'s success arm. A corollary of `ReadDir`'s body, not a second spec of
it: the snapshotter's `DBFilePath` (`Proof/.../snap/Snapshotter__DBFilePath.lean`) reads its directory
with it. Lean-first (KC-12, 2026-12-02).
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDirCore
public import Proof.os.NsSNE
public import Proof.os.ReaddirnamesNE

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

/-- See the file header. -/
theorem fileutil.ReadDir.wp_specNE
    (wp_Strings : sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Ext : filepath.Ext.spec (GF := GF) (hG := hG))
    (d : GoString) (sl : GoSlice) (gs : List GoFunc) (es : List GoString) (dqs : DFrac) (R : Roots)
    (j : Ino) (dq : DFrac) (qc : Qp) (N : NameSet) (dqn : DFrac) (h : NamesH)
    (hlen : es.length = gs.length) (hne : FsNoErrOn (· = d)) (hfit : PathFits d) :
    {{ osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        osPathS (GF := GF) R d dq j ∗ osCallPerm (GF := GF) (callKey R d) qc ∗ osNames (GF := GF) j N dqn h ∗
        sl ↦*{dqs} gs ∗ [∗list] i ↦ g ∈ gs, fileutil.withExtFn (GF := GF) g (es.getD i "") }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir)) (Val #d)) (Val #sl))
    {{ (r : GoSlice) (err : GoInterface), RET (PairV #r #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
        osNames j N dqn h ∗ sl ↦*{dqs} gs ∗
        ∃ names rs : List GoString, ⌜err = interface.nil ∧ (∀ b ∈ names, NameOk b) ∧
            (∀ b, N.Mem b → ((h.cur !! b).isSome ↔ b ∈ names)) ∧
            (∀ b, N.Mem b → names.count b ≤ 1) ∧ fileutil.ReadDirOut names (fileutil.optsExt es) rs⌝ ∗
          r ↦* rs }} := by
  have hino : FsNoErrIno := hne.mono (fun _ h => h.elim)
  iintro %Φ ⟨#Hinv, #Hsi, #Hpkg, Hp, Hperm, Hn, Hsl, #Hgs⟩ HΦ
  let OkN : List GoString → Prop := fun names => (∀ b ∈ names, NameOk b) ∧
    (∀ b, N.Mem b → ((h.cur !! b).isSome ↔ b ∈ names)) ∧ (∀ b, N.Mem b → names.count b ≤ 1) ∧
    names.length ≤ 2 ^ 44
  have hOk : ∀ names, OkN names → names.length ≤ 2 ^ 62 := fun names h => by
    have := h.2.2.2; omega
  have wpOpen : ∀ Φ : val → IProp GF,
      ⊢ iprop(isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ osPathS R d dq j ∗
          osCallPerm (callKey R d) qc ∗ osNames j N dqn h) -∗
        (∀ (f : Loc) (err : GoInterface),
          ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd d (DFrac.own 1) ∗
              iprop(os.ownOff f (W64 0) ∗ osDirFdS fd j .idle ∗ osInv) ∗
              iprop(osSharedInv R ∗ osNames j N dqn h ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc)) ∨
           (⌜err ≠ interface.nil⌝ ∗ (fun _ => iprop(False) : GoInterface → IProp GF) err ∗
              iprop(osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j N dqn h))) -∗
          Φ (PairV #f #err)) -∗
        WP (App (Val (@! os.Open)) (Val #d)) {{ Φ }} := by
    intro Φ
    iintro ⟨#Hosp0, #Hinv, #Hsi, Hp, Hperm, Hn⟩ HΦ
    wp_apply os.Open.wp_dirSNEOff d R j dq qc hne hfit $$ [Hp Hperm]
      as %f %err ⟨Hp, Hperm, %fd, %herr, Hf, Hoff, Hfd⟩
    · iframe; (repeat' isplitl []) <;> iassumption
    iapply HΦ; ileft; iexists fd; iframe
    isplitr
    · ipureintro; exact herr
    isplitl [] <;> iassumption
  have wpRead : ∀ (f : Loc) (fd n : w64) (Φ : val → IProp GF), ⊢ ⌜sint.Z n ≤ 0⌝ -∗
      os.ownFile f fd d (DFrac.own 1) -∗ iprop(os.ownOff f (W64 0) ∗ osDirFdS fd j .idle ∗ osInv) -∗
      iprop(osSharedInv R ∗ osNames j N dqn h ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc) -∗
      (∀ (r : GoSlice) (err : GoInterface), os.ownFile f fd d (DFrac.own 1) -∗
        iprop(osInv ∗ ∃ ph, osDirFdS fd j ph) -∗
        iprop(osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j N dqn h) -∗
        ((∃ names : List GoString, ⌜err = interface.nil ∧ OkN names⌝ ∗ r ↦* names) ∨
         (⌜err ≠ interface.nil⌝ ∗ (fun _ => iprop(False) : GoInterface → IProp GF) err)) -∗
        Φ (PairV #r #err)) -∗
      WP (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Readdirnames")) (Val #n))
        {{ Φ }} := by
    intro f fd n Φ
    iintro %hn Hf ⟨Hoff, Hfd, #Hinv⟩ ⟨#Hsi, Hn, Hp, Hperm⟩ HΦ
    wp_apply os.File.Readdirnames.wp_dirSNE f fd d (DFrac.own 1) R j N dqn h n hn d dq hino
      $$ [Hf Hoff Hfd Hn Hp] as %r %err ⟨Hf, Hn, Hp, %names, %hr, Hr, Hfd⟩
    · iframe; isplitl [] <;> iassumption
    obtain ⟨herr, h1, h2, h3, h4⟩ := hr
    iapply HΦ $$ Hf [Hfd] [Hp Hperm Hn]
    · isplitl []
      · iassumption
      iexists _; iexact Hfd
    · iframe
    ileft; iexists names; iframe; ipureintro; exact ⟨herr, h1, h2, h3, h4⟩
  have wpClose : ∀ (f : Loc) (fd : w64) (Φ : val → IProp GF),
      ⊢ os.ownFile f fd d (DFrac.own 1) -∗ iprop(osInv ∗ ∃ ph, osDirFdS fd j ph) -∗
        (∀ err : GoInterface, Φ #err) -∗
        WP (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #())) {{ Φ }} := by
    intro f fd Φ
    iintro Hf ⟨#Hinv, %ph, Hfd⟩ HΦ
    wp_apply os.File.Close.wp_dirS f fd d j ph $$ [Hf Hfd] as %err -
    · iframe; iassumption
    iapply HΦ
  wp_apply (fileutil.ReadDir.wp_core wp_Strings wp_Ext d sl gs es dqs _ _ _ _ _ OkN
    (fun _ => iprop(False)) (fun _ => iprop(False)) hlen hOk
    wpOpen wpRead wpClose) $$ [Hp Hperm Hn Hsl] as %r %err ⟨Hsl, ⟨Hp, Hperm, Hn⟩, Hr⟩
  · ihave #Hosp1 : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
    · iPkgInit
    iframe
    (repeat' isplitl []) <;> iassumption
  iapply HΦ
  iframe
  icases Hr with (⟨%names, %rs, %hr, Hr⟩ | ⟨-, Herr⟩)
  · obtain ⟨herr, ⟨h1, h2, h3, -⟩, hout⟩ := hr
    iexists names, rs; iframe; ipureintro; exact ⟨herr, h1, h2, h3, hout⟩
  · icases Herr with (H | H) <;> iexfalso <;> iexact H

end proof

end EtcdGrove
end Perennial
