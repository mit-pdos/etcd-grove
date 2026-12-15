/-
Lean-first (no Rocq counterpart).

The proof of `server.snapshot` (W3e, H46): under `s.snapMu` (`snapRes`: the claim on `snap`, `J`'s claim
if it holds a directory `J`, `γs`'s half), the reader's token `srvRd` borrows the directory's whole call
permission from `keyInv` (`keyInv_borrow`, given back by `keyInv_return` before the unlock). `Remove` of
the old `snap` by what it holds (`os.Remove.specAbsentS`, `specFileS`, `specDirS`), `OpenFile(O_EXCL)`
(`specCreateExclS`: a fresh empty file, or an error), `tx.WriteTo(fileWriter{f})` over the file's stream
(`fileWriterOkLe`), `Close`, then `bolt.Open` of the image (`fileHoldsM_of_image`, `.caller false`),
`sdb.View(hashRead)` over the whole committed state (`viewAU_own`), `sdb.Close` (`.tok`) and `Remove`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__snapshot
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.hashRead
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.etcdOptions
public import Spec.go_etcd_io.bbolt.Tx__WriteTo
public import Spec.go_etcd_io.bbolt.Open
public import Spec.go_etcd_io.bbolt.DB__Close
public import Spec.os.RemoveDirS
public import Spec.os.RemoveAbsentS
public import Spec.os.OpenFileExclS
public import Spec.os.File__Close
public import Perennial.Proof.sync.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SnapLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas
public import Proof.os.OpenFileTruncLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem server.snapshot.wp_proof
    (hRmAbs : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.Remove.specAbsentS (GF := GF) (hG := hG))
    (hRmFile : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.Remove.specFileS (GF := GF) (hG := hG))
    (hRmDir : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.Remove.specDirS (GF := GF) (hG := hG))
    (hOpenX : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.OpenFile.specCreateExclS (GF := GF) (hG := hG))
    (hFClose : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.File.Close.spec (GF := GF) (hG := hG))
    (wp_fw : fileWriter.Write.spec (GF := GF) (hG := hG))
    (hWriteTo : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.WriteTo.spec (GF := GF) (hG := hG))
    (wp_opts : etcdOptions.spec (GF := GF) (hG := hG))
    (hOpen : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
      [ReceiptBoundLe GF (2 ^ 63)], bbolt.Open.spec (GF := GF) (hG := hG))
    (hView : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.DB.View.spec (GF := GF) (hG := hG))
    (wp_hashRead : hashRead.spec (GF := GF) (hG := hG))
    (hDBClose : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.DB.Close.spec (GF := GF) (hG := hG)) :
    server.snapshot.spec (GF := GF) (hG := hG) := by
  intro _ _ _ _ _ s tx γ q D sn r
  wp_start as ⟨-, Htx, Hl2, Hrd⟩
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Pos : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  ihave #Pbolt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt $$ []
  · iPkgInit
  iunfold srvRd at Hrd
  icases Hrd with ⟨%R, %dir, %j, %γs, #Hsa, Hk⟩
  ihave #Hsa' := Hsa
  iunfold srvSnapAt at Hsa'
  icases Hsa' with ⟨#Hdir, #Hos, #Hsi, #Hkey, #Hmu⟩
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  wp_apply sync.Mutex.wp_Lock _ (sSnapMu s) (snapRes R dir j γs) $$ [$Psync $Hmu] as ⟨Hlocked, Hres⟩
  iunfold snapRes at Hres
  icases Hres with ⟨%hs, %qd, Hn, Hdc, Hpath, Hγs⟩
  iapply fupd_wp
  imod keyInv_borrow ⊤ CoPset.subseteq_top sn R dir γs r $$ [$Hkey $Hk $Hγs] with ⟨Hperm, Hγs⟩
  imodintro
  try wp_auto
  have hpath : (dir ++ [47#8, 115#8, 110#8, 97#8, 112#8] : GoString) = Fs.child dir snapName := rfl
  rw [hpath]
  wp_apply (wp_rmName hRmAbs hRmFile hRmDir snapName snapName_ok R dir j qd hs) $$ [$Pos $Hos $Hsi $Hpath $Hperm $Hn $Hdc]
    as %e0 ⟨Hpath, Hperm, %h1, Hn, Hdc, -⟩
  try wp_auto
  wp_apply (wp_createSnap hOpenX R dir j qd 1 h1 (W64 2 ||| W64 64 ||| W64 128) (W32 384)
      (by unfold Fs.OpenExclOk Fs.O_CREAT Fs.O_EXCL Fs.O_CLOEXEC; decide) (by decide))
    $$ [$Pos $Hos $Hsi $Hpath $Hperm $Hn $Hdc]
    as %f %err ⟨Hpath, Hperm, Hcr⟩
  icases Hcr with (⟨%fd, %i, %h2, ⟨%herr, %hfd, %hi⟩, Hf, Hoff, Hfd, Hm, Hn⟩ | ⟨%herr, %h2, Hn, Hdc⟩)
  rotate_left
  · -- `OpenFile` failed: `codeErr`
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl herr
      | ok ei => exact ⟨ei, rfl⟩
    try wp_auto
    iapply fupd_wp
    imod keyInv_return ⊤ CoPset.subseteq_top sn R dir γs r $$ [$Hkey $Hperm $Hγs] with ⟨Hk, Hγs⟩
    imodintro
    wp_apply sync.Mutex.wp_Unlock _ (sSnapMu s) (snapRes R dir j γs)
      $$ [$Psync $Hmu $Hlocked Hn Hdc Hpath Hγs]
    · iunfold snapRes; iexists h2, qd; iframe
    try wp_auto
    iapply HΦ
    iframe Htx Hl2
    isplitl [Hk]
    · iunfold srvRd; iexists R, dir, j, γs; iframe Hsa Hk
    iexists ({ code := cErr } : ResA)
    isplitl
    · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ipureintro; right; rfl
  subst herr
  try wp_auto
  have hwr : (Fs.openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)).writable = true := by
    unfold Fs.openFd; simp only; unfold Fs.O_RDONLY; decide
  have hm0 : Fs.newMeta.maps = ∅ := by simp [Fs.newMeta, Fs.initMeta]
  have hlo : Fs.newMeta.lo ≤ Fs.newMeta.size := by simp [Fs.newMeta, Fs.initMeta]
  have hsz : Fs.newMeta.size = 0 := by rfl
  ihave Hb0 := osBytes_nil (GF := GF) (Fs.openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)).ino 0
    (DFrac.own 1)
  ihave Hm : Fs.osMeta (Fs.openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)).ino (DFrac.own 1)
    Fs.newMeta $$ [Hm]
  · rw [show (Fs.openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)).ino = i from rfl]; iexact Hm
  ihave HW := os.fileW_start f fd (Fs.child dir snapName) (DFrac.own 1) (DFrac.own 1)
    (Fs.openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)) Fs.newMeta 0 [] hlo (Nat.zero_le _)
    (by rw [hsz]; rfl) $$ [$Hf $Hfd $Hoff $Hm $Hb0]
  ihave #Hwok := fileWriterOkLe wp_fw f fd (Fs.child dir snapName) (DFrac.own 1) (DFrac.own 1)
    (Fs.openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)) Fs.newMeta 0 []
    (([] : List w8).length + bbolt.boltMaxMapSize) hfd hwr hm0
    (by simp only [List.length_nil, bbolt.boltMaxMapSize]; omega) $$ [$Hpkg $Hos]
  icases bbolt.boltTx_le tx γ q D $$ Htx with ⟨Htx, %T, #HT, #HTle⟩
  wp_apply (hWriteTo tx γ q D (fileWriterWi f)
      (fun _ out => os.fileW f fd (Fs.child dir snapName) (DFrac.own 1) (DFrac.own 1)
        (Fs.openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)) Fs.newMeta 0 [] out)
      (os.fileB f fd (Fs.child dir snapName) (DFrac.own 1) (DFrac.own 1)
        (Fs.openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)) Fs.newMeta 0 [])
      false [] T (writerPlain_fileWriter f))
    $$ [$Htx $HTle $Hwok $HW] as %nw %werr ⟨Htx, Hwr⟩
  try wp_auto
  icases Hwr with (⟨%bs, HW, %hok⟩ | ⟨%hwe, #Hes, Hb⟩)
  rotate_left
  · -- `WriteTo` failed: `Close`, `Remove`, `codeErr`
    obtain ⟨wei, rfl⟩ : ∃ e, werr = GoInterface.ok e := by
      cases werr with
      | nil => exact absurd rfl hwe
      | ok e => exact ⟨e, rfl⟩
    ihave Hfh : os.ownFile f fd (Fs.child dir snapName) (DFrac.own 1) ∗
        Fs.osFd fd (DFrac.own 1) (Fs.openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)) $$ [Hb]
    · icases Hb with (⟨%bs, HW⟩ | ⟨%out, %xs, HB⟩)
      · iunfold os.fileW at HW
        icases HW with ⟨%m, %ys, -, Hf, Hfd, -, -, -⟩
        iframe
      · iunfold os.fileB at HB
        icases HB with ⟨%o', %m, %ys, -, Hf, Hfd, -, -⟩
        iframe
    icases Hfh with ⟨Hf, Hfd⟩
    ihave Hlt := lockToks_openFd (GF := GF) fd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)
    try wp_auto
    wp_apply hFClose f fd (Fs.child dir snapName) (Fs.openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)) $$ [$Hos $Hf $Hfd $Hlt]
      as %cerr ⟨-, -, -⟩
    try wp_auto
    ihave Hdc := snapDirClaim_notDir (GF := GF) h2 (fun J hJ => by rw [hi] at hJ; cases hJ)
    wp_apply (wp_rmName hRmAbs hRmFile hRmDir snapName snapName_ok R dir j qd h2) $$ [$Pos $Hos $Hsi $Hpath $Hperm $Hn Hdc]
      as %e1 ⟨Hpath, Hperm, %hX, Hn, Hdc, -⟩
    · iexact Hdc
    try wp_auto
    iapply fupd_wp
    imod keyInv_return ⊤ CoPset.subseteq_top sn R dir γs r $$ [$Hkey $Hperm $Hγs] with ⟨Hk, Hγs⟩
    imodintro
    wp_apply sync.Mutex.wp_Unlock _ (sSnapMu s) (snapRes R dir j γs)
      $$ [$Psync $Hmu $Hlocked Hn Hdc Hpath Hγs]
    · iunfold snapRes; iexists hX, qd; iframe
    try wp_auto
    iapply HΦ
    iframe Htx Hl2
    isplitl [Hk]
    · iunfold srvRd; iexists R, dir, j, γs; iframe Hsa Hk
    iexists ({ code := cErr } : ResA)
    isplitl
    · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ipureintro; right; rfl
  -- `WriteTo` succeeded
  obtain ⟨rfl, himg, hle, hlen⟩ := hok
  iunfold os.fileW at HW
  icases HW with ⟨%m, %ys, %Hso, Hf, Hfd, -, Hm, Hbs⟩
  rw [List.nil_append] at Hso
  obtain ⟨hys, hmsz, hmm⟩ := streamOk_image Hso hsz
  ihave Hlt := lockToks_openFd (GF := GF) fd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)
  try wp_auto
  wp_apply hFClose f fd (Fs.child dir snapName) (Fs.openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)) $$ [$Hos $Hf $Hfd $Hlt]
    as %cerr ⟨-, -, -⟩
  try wp_auto
  cases cerr with
  | ok ce =>
    try wp_auto
    ihave Hdc := snapDirClaim_notDir (GF := GF) h2 (fun J hJ => by rw [hi] at hJ; cases hJ)
    wp_apply (wp_rmName hRmAbs hRmFile hRmDir snapName snapName_ok R dir j qd h2) $$ [$Pos $Hos $Hsi $Hpath $Hperm $Hn Hdc]
      as %e1 ⟨Hpath, Hperm, %hX, Hn, Hdc, -⟩
    · iexact Hdc
    try wp_auto
    iapply fupd_wp
    imod keyInv_return ⊤ CoPset.subseteq_top sn R dir γs r $$ [$Hkey $Hperm $Hγs] with ⟨Hk, Hγs⟩
    imodintro
    wp_apply sync.Mutex.wp_Unlock _ (sSnapMu s) (snapRes R dir j γs)
      $$ [$Psync $Hmu $Hlocked Hn Hdc Hpath Hγs]
    · iunfold snapRes; iexists hX, qd; iframe
    try wp_auto
    iapply HΦ
    iframe Htx Hl2
    isplitl [Hk]
    · iunfold srvRd; iexists R, dir, j, γs; iframe Hsa Hk
    iexists ({ code := cErr } : ResA)
    isplitl
    · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ipureintro; right; rfl
  | nil =>
  try wp_auto
  -- the file holds `D`: `bolt.Open` at the caller's
  rw [show (Fs.openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000)).ino = i from rfl] at *
  ihave Hrc := bbolt.boltImageRcpt_of_le (GF := GF) (ys.map Prod.fst) T (by rw [hys]; exact hle) $$ HT
  ihave Hfh := bbolt.fileHoldsM_of_image (GF := GF) i m ys D (by rw [hmm]; exact hm0) hmsz
    (by rw [hys]; exact himg) (by rw [← hys, List.length_map] at hlen; exact hlen) $$ [$Hm $Hbs $Hrc]
  ihave Hnh : bbolt.nameHolds (GF := GF) h2 snapName D $$ [Hfh]
  · unfold bbolt.nameHolds; ileft; iexists i; iframe Hfh; ipureintro; exact hi
  wp_apply wp_opts as %opts ⟨Hopts, %hok⟩
  ihave Hopts := optsAtSyncs_noErrS opts (DFrac.own 1) etcdOptsM false $$ Hopts
  ihave Hopts : bbolt.openOpts (GF := GF) (.caller false) opts (DFrac.own 1) etcdOptsM $$ [Hopts]
  · unfold bbolt.openOpts; iexact Hopts
  ihave Hhold : bbolt.openHold (GF := GF) (.caller false) snapDbN dir j snapName h2 D $$ [Hn Hnh]
  · simp only [bbolt.openHold]
    isplitl [Hn]
    · iexact Hn
    · ileft; iexact Hnh
  wp_apply (hOpen (.caller false) snapDbN 2 R dir snapName (DFrac.own qd) j 1 h2 (W32 384) opts
      (DFrac.own 1) etcdOptsM D snapName_ok (by decide) trivial)
    $$ [$Pbolt $Hos $Hsi $Hpath $Hperm $Hhold $Hopts]
    as %db %oerr ⟨-, Hpath, Hperm, %oc, Hco, Hor⟩
  · iframe
    isplitr
    · ipureintro; exact snapDbN_osN
    isplitr
    · ipureintro; exact hok
    ileft; ipureintro; rfl
  ihave Hco : crOut j (.only [snapName]) snapName h2 (DFrac.own 1) oc $$ [Hco]
  · simp only [bbolt.openOut]; iexact Hco
  icases crOut_snapFile j h2 i hi oc $$ Hco with ⟨%h3, Hn, %hf3⟩
  ihave Hdc := snapDirClaim_notDir (GF := GF) h3
    (fun J hJ => by obtain ⟨i', hi'⟩ := hf3; rw [hi'] at hJ; cases hJ)
  icases Hor with (⟨%hoe, %γ', %i', ⟨%hns, %hlvl, -⟩, #Hdb, Hino, Hgot⟩ | %hoe)
  rotate_left
  · -- `bolt.Open` failed
    obtain ⟨hne, -⟩ := hoe
    obtain ⟨oei, rfl⟩ : ∃ e, oerr = GoInterface.ok e := by
      cases oerr with
      | nil => exact absurd rfl hne
      | ok e => exact ⟨e, rfl⟩
    try wp_auto
    wp_apply (wp_rmName hRmAbs hRmFile hRmDir snapName snapName_ok R dir j qd h3) $$ [$Pos $Hos $Hsi $Hpath $Hperm $Hn Hdc]
      as %e1 ⟨Hpath, Hperm, %hX, Hn, Hdc, -⟩
    · iexact Hdc
    try wp_auto
    iapply fupd_wp
    imod keyInv_return ⊤ CoPset.subseteq_top sn R dir γs r $$ [$Hkey $Hperm $Hγs] with ⟨Hk, Hγs⟩
    imodintro
    wp_apply sync.Mutex.wp_Unlock _ (sSnapMu s) (snapRes R dir j γs)
      $$ [$Psync $Hmu $Hlocked Hn Hdc Hpath Hγs]
    · iunfold snapRes; iexists hX, qd; iframe
    try wp_auto
    iapply HΦ
    iframe Htx Hl2
    isplitl [Hk]
    · iunfold srvRd; iexists R, dir, j, γs; iframe Hsa Hk
    iexists ({ code := cErr } : ResA)
    isplitl
    · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ipureintro; right; rfl
  subst hoe
  ihave Hgot : iprop(bbolt.boltState γ' 1 D ∗ bbolt.boltCloser γ') $$ [Hgot]
  · simp only [bbolt.openGot]
    icases Hgot with ⟨Hst, Hcl, -⟩
    iframe
  icases Hgot with ⟨Hst, Hcl⟩
  try wp_auto
  icases (bbolt.boltState_eq_V γ' 1 D).1 $$ Hst with ⟨%ν0, Hst⟩
  ihave Hau := viewAU_own γ' D ν0 $$ Hst
  ihave Hau : bbolt.ncAUd false (fun P' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), bbolt.boltStateV γ' q D ν }>
      @ ⊤ \ ↑γ'.ns, ∅ <{ bbolt.boltStateV γ' q D ν, COMM P' (D, ν) }>))
      (fun x : Data × Nat => iprop(⌜x.1 = D⌝)) $$ [Hau]
  · simp only [bbolt.ncAUd]; iexact Hau
  ihave Hl2 : levelTok γ'.lvl $$ [Hl2]
  · rw [hlvl]; iexact Hl2
  wp_apply (hView false db γ' _ (fun x : Data × Nat => iprop(⌜x.1 = D⌝))
      (fun e => iprop(⌜e = GoInterface.nil⌝ ∗ ∃ sl : GoSlice, bs_ptr ↦ sl ∗
        dumpOwn (DFrac.own 1) sl (dumpA D))))
    $$ [$Hdb $Hl2 $Hau bs] as %verr ⟨Hl2, Hvr⟩
  · iintro %tx' %D' %ν #Htxdb Htx' %hP #Hsyn
    simp only at hP
    subst hP
    try wp_auto
    wp_apply (wp_hashRead tx' γ' (1 : Qp).half (bbolt.TxView.ro D')) $$ [$Hpkg $Htx'] as %dsl ⟨Htx', Hd⟩
    · ipureintro; intro h; cases h
    try wp_auto
    iexists GoInterface.nil
    isplitr
    · ipureintro; rfl
    iframe Htx'
    isplitr
    · ipureintro; rfl
    iexists dsl
    iframe
  ihave Hl2 : levelTok 2 $$ [Hl2]
  · rw [← hlvl]; iexact Hl2
  try wp_auto
  ihave Hch : bbolt.closeHold (GF := GF) .tok γ' i' D $$ []
  · simp only [bbolt.closeHold]; iempintro
  wp_apply (hDBClose .tok db γ' i' D) $$ [$Hdb $Hino $Hcl $Hch] as %ce -
  try wp_auto
  wp_apply (wp_rmName hRmAbs hRmFile hRmDir snapName snapName_ok R dir j qd h3) $$ [$Pos $Hos $Hsi $Hpath $Hperm $Hn Hdc]
    as %e1 ⟨Hpath, Hperm, %hX, Hn, Hdc, -⟩
  · iexact Hdc
  icases Hvr with (⟨%hve, %dsl, Hbsp, Hd⟩ | ⟨%hve, -, -⟩)
  rotate_left
  · obtain ⟨vei, rfl⟩ : ∃ e, verr = GoInterface.ok e := by
      cases verr with
      | nil => exact absurd rfl hve
      | ok e => exact ⟨e, rfl⟩
    try wp_auto
    iapply fupd_wp
    imod keyInv_return ⊤ CoPset.subseteq_top sn R dir γs r $$ [$Hkey $Hperm $Hγs] with ⟨Hk, Hγs⟩
    imodintro
    wp_apply sync.Mutex.wp_Unlock _ (sSnapMu s) (snapRes R dir j γs)
      $$ [$Psync $Hmu $Hlocked Hn Hdc Hpath Hγs]
    · iunfold snapRes; iexists hX, qd; iframe
    try wp_auto
    iapply HΦ
    iframe Htx Hl2
    isplitl [Hk]
    · iunfold srvRd; iexists R, dir, j, γs; iframe Hsa Hk
    iexists ({ code := cErr } : ResA)
    isplitl
    · iapply resOwn_plain; ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ipureintro; right; rfl
  subst hve
  try wp_auto
  iapply fupd_wp
  imod keyInv_return ⊤ CoPset.subseteq_top sn R dir γs r $$ [$Hkey $Hperm $Hγs] with ⟨Hk, Hγs⟩
  imodintro
  wp_apply sync.Mutex.wp_Unlock _ (sSnapMu s) (snapRes R dir j γs)
    $$ [$Psync $Hmu $Hlocked Hn Hdc Hpath Hγs]
  · iunfold snapRes; iexists hX, qd; iframe
  try wp_auto
  iapply HΦ
  iframe Htx Hl2
  isplitl [Hk]
  · iunfold srvRd; iexists R, dir, j, γs; iframe Hsa Hk
  iexists ({ dump := dumpA D } : ResA)
  isplitl [Hd]
  · iapply resOwn_dump
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iexact Hd
  ipureintro; left; rfl

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
