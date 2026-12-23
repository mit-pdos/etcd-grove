/- During offline restore, etcdutl calls CreateDirAll on the final WAL path
before wal.Create. Its empty directory survives the initial Exist test and
is removed by renameWAL before the rename. Both calls use the directory
claims from CreateDirAll, before the live WAL invariant is installed. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateArea
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateTmp

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- An empty directory contains no segment. Preserve the entire parent
entry and the empty directory for the later RemoveAll at publication. -/
theorem wal.Exist.wp_proofEmpty (R : Roots) (d b : GoString) (j J : Ino) (qd : Qp) (h hJ : NamesH)
    (hb : NameOk b) (hd : h.cur !! b = some (.dir J)) (hem : hJ.cur = ∅)
    (hfs : FsNoErr) (hfit : PathFits (child d b)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
       osInv ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
       osNames j (.only [b]) (DFrac.own 1) h ∗ osNames J (.except []) (DFrac.own 1) hJ }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(child d b)))
    {{ RET #false; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
        osNames j (.only [b]) (DFrac.own 1) h ∗ osNames J (.except []) (DFrac.own 1) hJ }} := by
  wp_start as ⟨#Hi, #Hsi, Hp, Hperm, Hn, HJ⟩
  ihave #Hfu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  try wp_auto
  wp_apply walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_WithExt as %g #Hg
  try wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  try wp_auto
  obtain ⟨e, a', b', hqd, hqq⟩ := os.qp_common qd 1
  subst hqd
  icases (osPathS_frac R d e a' j).1 $$ Hp with ⟨Hpe, Hpa⟩
  icases (osNames_join j (.only [b]) e b' h hqq).2 $$ Hn with ⟨Hne, Hnb⟩
  ihave Hpc := osPathS_child R d b (DFrac.own e) j J h hb hd $$ Hpe Hne
  icases osCallPerm_child R d b _ j 1 $$ Hpa Hperm with ⟨Hpa, Hperm⟩
  wp_apply walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_ReadDir (child d b) _ [g] [go!".wal"] _ R J _
    1 (.except []) _ hJ rfl $$ [Hpc Hperm HJ Hosl] as %rs %err ⟨Hpc, Hperm, HJ, -, Hout⟩
  · iframe; iframe #
    iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
    simp only [List.getD_cons_zero]
    iexact Hg
  icases Hout with (⟨%names, %rs', %hout, Hrs⟩ | ⟨%herr, -, -⟩)
  rotate_left
  · exact absurd ⟨hfs.on, hfit, hfs.on⟩ herr.2
  obtain ⟨rfl, -, hmem, -, srt, hp, -, rfl⟩ := hout
  have hn : names = [] := by
    cases names with
    | nil => rfl
    | cons x xs =>
      have hsome := (hmem x (by simp [NameSet.Mem])).2 List.mem_cons_self
      simp [hem] at hsome
  subst names
  have hs : srt = [] := List.eq_nil_of_length_eq_zero hp.length_eq.symm
  subst srt
  ihave %hlen := ownSlice_len _ _ _ $$ Hrs
  have hz : rs.len = W64 0 := by
    simp only [List.filter_nil, ite_self, List.length_nil] at hlen
    word
  icases Fs.osPathS_unchild R d b j J e a' hb $$ [Hpc Hpa] with ⟨%h', Hp, Hne, %-⟩
  · iframe
  icases osCallPerm_unchild R d b _ j 1 $$ Hp Hperm with ⟨Hp, Hperm⟩
  icases osNames_agree j (.only [b]) _ _ h' h $$ Hne Hnb with %he
  subst he
  ihave Hn := (osNames_join j (.only [b]) e b' h' hqq).1 $$ [Hne Hnb]
  · iframe
  wp_auto
  rw [decide_eq_true hz, Bool.not_true]
  iapply HΦ
  iframe

/-- The old name is free after renameWAL's RemoveAll. This is a fact about
the current names only, prior to the parent sync. -/
theorem wal.wp_removeEmpty (R : Roots) (d b : GoString) (j J : Ino) (qd : Qp) (h hJ : NamesH)
    (hb : NameOk b) (hd : h.cur !! b = some (.dir J)) (hem : hJ.cur = ∅)
    (hfs : FsNoErr) (hpd : PathFits d) (hfit : PathFits (child d b)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗
       osInv ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
       osNames j (.only [b]) (DFrac.own 1) h ∗ osNames J (.except []) (DFrac.own 1) hJ }}
      (App (Val (@! os.RemoveAll)) (Val #(child d b)))
    {{ RET #interface.nil; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
        ∃ h', osNames j (.only [b]) (DFrac.own 1) h' ∗ ⌜h'.cur !! b = none⌝ }} := by
  have hcov : SubCover [(J, NameSet.except [], hJ)] (h.cur !! b) := by
    rw [hd]
    apply subCover_single
    intro x n hx
    simp [hem] at hx
  have hrank : ClRanked [(J, NameSet.except [], hJ)] := by
    refine ⟨fun _ => 0, ?_⟩
    intro c hc x K hx
    obtain rfl := List.mem_singleton.1 hc
    simp [hem] at hx
  iintro %Φ ⟨#Hpkg, #Hi, #Hsi, Hp, Hperm, Hn, HJ⟩ HΦ
  wp_apply walfs.os.wp_RemoveAllSubSNE d b j R qd h _ hb hcov hrank hfs hpd hfit
    $$ [Hp Hperm Hn HJ] as ⟨Hp, Hperm, %h', %cl', Hn, -, %hpost⟩
  · iframe Hp Hperm Hn; iframe #
    iunfold osClaimsW
    iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
    iexact HJ
  iapply HΦ
  iframe Hp Hperm
  iexists h'
  iframe Hn
  ipureintro
  exact hpost.2.2

end Perennial.EtcdGrove
