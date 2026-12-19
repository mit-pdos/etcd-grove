/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__createDefragTmpDB.lean` (#92 landing 2a-bis, B5):
`filepath.Dir(b.db.Path())` is the directory `d` (`d` a clean absolute path, as every path in the shared mode is),
`os.CreateTemp(d, "db.tmp.*")` creates a fresh file at a temporary name (`tmpNames`' claim covers every name it may
try), the options copied with `OpenFile` the closure returning the file (`ofRet`), `Mlock` off and `NoSync` on, and
`bolt.Open` at the holder `file` (bbolt's `Open.spec`: the caller's own file, empty). `Open`'s error is refuted: the
file system does not fail (`FsNoErrAll`), the name holds the file and the path fits (`os.CreateTemp.spec`'s
`PathFits`, B5). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__createDefragTmpDB
public import Spec.go_etcd_io.bbolt.Open
public import Spec.os.CreateTemp
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmpAttempt
public import Spec.os.File__Name
public import Spec.path.filepath.Dir
public import Proof.path.filepath.PkgInit
public import Proof.path.filepath.Names
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas
public import Proof.go_etcd_io.bbolt.Options

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs go_etcd_io.etcd.server.v3.storage.backend backend

section pure
variable [GooseExts]

/-- `os.namesNoDir` of a claim restricted to some of its names. -/
private theorem cdt_namesNoDir_restrict {j : Ino} {N M M' : NameSet} {h : NamesH} {n : Nat}
    (hs : os.namesNoDir j N h n) (hM : ∀ b, M.Mem b → N.Mem b) (hM' : ∀ b, M.Mem b → M'.Mem b) :
    os.namesNoDir j M (h.restrict j M') n := by
  intro b hb K hK i
  rw [NamesH.valAfter_restrict h j M' K b (hM' b hb)]
  exact hs b (hM b hb) K hK i

end pure

/-- `filepath.Dir(d/b)` of a clean absolute `d` and a name `b`: `d`. -/
private theorem cdt_dir_child {d b : GoString} (hd : filepath.CleanAbs d) (hb : NameOk b) :
    path.dirModel (child d b) = d := by
  have h := filepath.dirModel_name d b hd (WalFs.cleanSeg_of_nameOk hb)
  have e : d ++ [path.slash] ++ b = child d b := by simp [child]; rfl
  rw [e] at h
  exact h

/-- A clean absolute path is not empty and does not end with `/` (`os.CreateTemp.spec`'s premises). -/
private theorem cdt_cleanAbs_last {d : GoString} (hd : filepath.CleanAbs d) :
    d ≠ [] ∧ d.getLast? ≠ some slashB := by
  obtain ⟨segs, hne, hs, rfl⟩ := hd
  obtain ⟨segs', s, rfl⟩ : ∃ segs' s, segs = segs' ++ [s] :=
    ⟨segs.dropLast, segs.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  have hcs := hs s (by simp)
  have hsne : s ≠ [] := hcs.1
  obtain ⟨s', c, rfl⟩ : ∃ s' c, s = s' ++ [c] :=
    ⟨s.dropLast, s.getLast hsne, (List.dropLast_concat_getLast hsne).symm⟩
  have hc : c ≠ path.slash := hcs.2.1 c (by simp)
  have hp : path.segsPath (segs' ++ [s' ++ [c]]) = (path.segsPath segs' ++ [path.slash] ++ s') ++ [c] := by
    unfold path.segsPath
    rw [List.foldl_append]
    simp
  rw [hp]
  refine ⟨by simp, ?_⟩
  rw [List.getLast?_concat]
  intro h
  apply hc
  have : c = slashB := Option.some.inj h
  rw [this]; rfl

/-- `CreateTemp(dir, "db.tmp.*")`'s names are the defragmentation's temporary names. -/
private theorem cdt_tmpName (k : w64) (hk : k.toNat < 2 ^ 32) :
    defragTmpName (os.tmpName go!"db.tmp.*" k) := by
  refine ⟨k.toNat, hk, ?_⟩
  have hp : os.tmpPfx go!"db.tmp.*" = go!"db.tmp." := by decide
  have hs : os.tmpSfx go!"db.tmp.*" = [] := by decide
  have hw : W64 (k.toNat : Int) = k := by simp [W64]
  unfold os.tmpName decStr
  rw [hp, hs, List.append_nil, hw]

/-- `CreateTemp`'s descriptor (`O_RDWR|O_CREATE|O_EXCL|O_CLOEXEC`): read-write. -/
private theorem cdt_openFd (i : Ino) :
    openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 524288) = ⟨i, true, true, none, none⟩ := by
  have h1 : (W64 2 ||| W64 64 ||| W64 128 ||| W64 524288).toNat % 4 = 2 := by decide
  simp only [openFd, h1, O_WRONLY, O_RDONLY]; rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- A path in the shared mode is a clean absolute path; the spine kept. -/
private theorem cdt_osPathS_cleanAbs [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (R : Roots) (d : GoString) (dq : DFrac) (j : Ino) :
    osPathS (GF := GF) R d dq j ⊢ osPathS R d dq j ∗ ⌜filepath.CleanAbs d⌝ := by
  unfold osPathS
  iintro ⟨%r, %j0, %cs, %h, Hs⟩
  obtain ⟨hR, hr, hcs, rfl⟩ := h
  isplitl [Hs]
  · iexists r, j0, cs; iframe; ipureintro; exact ⟨hR, hr, hcs, rfl⟩
  · ipureintro; exact WalFs.cleanAbs_joinPath hR hr hcs

private theorem cdt_attempt [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (hX : os.OpenFile.specCreateExclSnc (GF := GF) (hG := hG))
    (d : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp) (γ : GName) (h : NamesH) :
    os.CreateTemp.attempt (GF := GF) (hG := hG) d go!"db.tmp.*" R j dq qc (tmpIdle (some γ) j h) (tmpPicked (some γ) j h) := by
  intro k hk
  iintro %Φ ⟨#Hpkg, #Hos, #Hsh, Hp, Hc, Hn⟩ HΦ
  isimp only [tmpIdle] at Hn
  icases Hn with ⟨#Hi, Hg⟩
  iapply (wp_defragTmp_attempt hX R d _ j dq qc γ tmpN tmpN_au
    ((mem_defragTmpList _).2 (cdt_tmpName k hk)) (W64 2 ||| W64 64 ||| W64 128) (W32 384)
    (by unfold Fs.OpenExclOk Fs.O_CREAT Fs.O_EXCL Fs.O_CLOEXEC; decide) (by decide)
    (os.tmpName_nameOk _ _ (by decide) (by decide))) $$ [$Hpkg $Hos $Hsh $Hp $Hc $Hi $Hg]
  iintro !> %f %err ⟨Hp, Hc, Hres⟩
  iapply HΦ
  iframe Hp Hc
  icases Hres with (⟨%fd, %x, %s, %i, %hb, ⟨%he, %hf, %hi, %hfit⟩, Hn, Hg, Hfile⟩ | ⟨Hg, Herr⟩)
  · ileft; iexists fd, x, s, i; iframe Hfile
    isplitr
    · ipureintro; exact ⟨he, hf, hfit⟩
    iunfold tmpPicked; iexists hb, h
    simp only [tmpQ, tmpRest]
    iframe Hn Hi Hg
    ipureintro; exact ⟨hi, by simp⟩
  · iright; iframe Herr
    simp only [tmpIdle]; iframe Hi Hg

private theorem cdt_temp [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (hCT : os.CreateTemp.spec (GF := GF) (hG := hG))
    (hWith : os.CreateTemp.specWith (GF := GF) (hG := hG))
    (hX : os.OpenFile.specCreateExclSnc (GF := GF) (hG := hG))
    (d : GoString) (R : Roots) (j : Ino) (qd qc : Qp) (h : NamesH) (m : Option GName)
    (hdne : d ≠ []) (hdl : d.getLast? ≠ some slashB) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ osPathS R d (.own qd) j ∗
        osCallPerm (callKey R d) qc ∗ tmpIdle m j h }}
      (App (App (Val (@! os.CreateTemp)) (Val #d)) (Val #(go!"db.tmp.*" : GoString)))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d (.own qd) j ∗ osCallPerm (callKey R d) qc ∗
      ((∃ (k fd : w64) (i : Ino), ⌜err = interface.nil ∧ k.toNat < 2 ^ 32 ∧ 0 ≤ fd.toInt ∧
              PathFits (child d (os.tmpName go!"db.tmp.*" k))⌝ ∗
          tmpPicked m j h (os.tmpName go!"db.tmp.*" k) i ∗ osMeta i (.own 1) newMeta ∗
          os.ownFile f fd (child d (os.tmpName go!"db.tmp.*" k)) (.own 1) ∗
          osFd fd (.own 1) (openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000))) ∨
       (⌜err ≠ interface.nil ∧ f = null⌝ ∗ fmtErrorOk err ∗ ∃ h' : NamesH, tmpIdle m j h' ∗
          ⌜m = none → ∀ n, os.namesNoDir j ((NameSet.only defragTmpList).diff []) h n →
            os.namesNoDir j ((NameSet.only defragTmpList).diff []) h' n⌝)) }} := by
  iintro %Φ ⟨#Hospkg, #Hos, #Hsi, Hp, Hperm, Hn⟩ HΦ
  cases m with
  | some γ =>
    iapply (hWith d go!"db.tmp.*" R j (.own qd) qc _ _ hdne hdl (by decide) (by decide)
      (cdt_attempt hX d R j _ qc γ h)) $$ [$Hospkg $Hos $Hsi $Hp $Hperm $Hn]
    iintro !> %tf %err ⟨Hp, Hperm, Hres⟩
    iapply HΦ; iframe Hp Hperm
    icases Hres with (⟨%k, %fd, %x, %s, %i, %hr, Hpick, -, Hm, Hf, -, Hfd⟩ | ⟨Hn, %he, #Hfmt⟩)
    · ileft; iexists k, fd, i; iframe Hpick Hm Hf Hfd; ipureintro; exact hr
    · iright; isplitr
      · ipureintro; exact he
      ihave #Hfe := fmtErrorOkOrNil_ne _ he.1 $$ Hfmt
      iframe Hfe
      iexists h; iframe Hn; ipureintro; simp
  | none =>
    isimp only [tmpIdle, tmpNames] at Hn
    iapply wp_fupd
    wp_apply (hCT d go!"db.tmp.*" R j (DFrac.own qd) qc ((NameSet.only defragTmpList).diff []) h hdne hdl
        (by decide) (by decide)
        (fun k hk => ((NameSet.only defragTmpList).mem_diff [] _).2
          ⟨(mem_defragTmpList _).2 (cdt_tmpName k hk), by simp⟩))
      $$ [$Hospkg $Hos $Hsi $Hp $Hperm $Hn] as %tf %err ⟨Hp, Hperm, %h', Hn, %hother, %hnd, Hres⟩
    icases Hres with (⟨%k, %fd, %x, %s, %i, %hres, -, Hm, Hf, -, Hfd⟩ | ⟨⟨%herr, %hf⟩, #Hok⟩)
    rotate_left
    · imodintro; iapply HΦ; iframe Hp Hperm; iright
      isplitr
      · ipureintro; exact ⟨herr, hf⟩
      ihave #Hfmt := fmtErrorOkOrNil_ne _ herr $$ Hok
      iframe Hfmt
      iexists h'
      simp only [tmpIdle, tmpNames]
      iframe Hn; ipureintro; exact fun _ => hnd
    obtain ⟨rfl, hk, hfd, hcur, hfit⟩ := hres
    -- the claim on the file's name split off the others'
    have hbnN : ((NameSet.only defragTmpList).diff []).Mem (os.tmpName go!"db.tmp.*" k) :=
      ((NameSet.only defragTmpList).mem_diff [] _).2 ⟨(mem_defragTmpList _).2 (cdt_tmpName k hk), by simp⟩
    imod osNames_split R j _ [os.tmpName go!"db.tmp.*" k] h' CoPset.subseteq_top $$ Hsi Hn with ⟨Hb, Hr⟩
    imod osNames_rekey R j _ (.only [os.tmpName go!"db.tmp.*" k]) _
      (fun c => by
        rw [NameSet.mem_inter]
        show _ ↔ c ∈ [_]
        constructor
        · exact fun h => h.2
        · intro h; rw [List.mem_singleton] at h; subst h; exact ⟨hbnN, List.mem_singleton_self _⟩)
      CoPset.subseteq_top $$ Hsi Hb with Hb
    imod osNames_rekey R j _ ((NameSet.only defragTmpList).diff [os.tmpName go!"db.tmp.*" k]) _
      (fun c => by simp only [NameSet.mem_diff, List.not_mem_nil, not_false_eq_true, _root_.and_true])
      CoPset.subseteq_top $$ Hsi Hr with Hr
    have hbcur : (h'.restrict j (((NameSet.only defragTmpList).diff []).inter [os.tmpName go!"db.tmp.*" k])).cur !!
        os.tmpName go!"db.tmp.*" k = some (.file i) := by
      show restrictN _ h'.cur !! _ = _
      rw [restrictN_lookup _ _ _ ((NameSet.mem_inter _ _ _).2 ⟨hbnN, List.mem_singleton_self _⟩)]
      exact hcur
    imodintro
    iapply HΦ; iframe Hp Hperm; ileft
    iexists k, fd, i; iframe Hm Hf Hfd
    isplitr
    · ipureintro; exact ⟨rfl, hk, hfd, hfit⟩
    iunfold tmpPicked
    iexists h'.restrict j (((NameSet.only defragTmpList).diff []).inter [os.tmpName go!"db.tmp.*" k]),
      h'.restrict j (((NameSet.only defragTmpList).diff []).diff [os.tmpName go!"db.tmp.*" k])
    simp only [tmpQ, tmpRest, tmpNames]
    iframe Hb Hr
    ipureintro
    refine ⟨hbcur, ?_⟩
    intro _ n hs
    have hs' := hnd n hs
    refine ⟨cdt_namesNoDir_restrict hs' (fun c hc => ?_) (fun c hc => ?_),
      cdt_namesNoDir_restrict hs'
        (fun c hc => (NameSet.mem_diff _ _ c).2 ⟨((NameSet.mem_diff _ _ c).1 hc).1, by simp⟩)
        (fun c hc => (NameSet.mem_diff _ _ c).2
          ⟨(NameSet.mem_diff _ _ c).2 ⟨((NameSet.mem_diff _ _ c).1 hc).1, by simp⟩, ((NameSet.mem_diff _ _ c).1 hc).2⟩)⟩
    · have hc' : c = os.tmpName go!"db.tmp.*" k := by simpa [NameSet.Mem] using hc
      subst hc'; exact hbnN
    · have hc' : c = os.tmpName go!"db.tmp.*" k := by simpa [NameSet.Mem] using hc
      subst hc'; exact (NameSet.mem_inter _ _ _).2 ⟨hbnN, List.mem_singleton_self _⟩


/-- `b.createDefragTmpDB()`: see the file header. -/
theorem backend.backend.createDefragTmpDB.wp_proof
    (hDir : filepath.Dir.spec (GF := GF) (hG := hG))
    (hCT : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], os.CreateTemp.spec (GF := GF) (hG := hG))
    (hWith : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], os.CreateTemp.specWith (GF := GF) (hG := hG))
    (hX : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], os.OpenFile.specCreateExclSnc (GF := GF) (hG := hG))
    (hName : os.File.Name.spec (GF := GF) (hG := hG))
    (hOpen : bbolt.Open.spec (GF := GF) (hG := hG)) :
    backend.backend.createDefragTmpDB.spec (GF := GF) (hG := hG) := by
  intro S ok has ne hT hR b db lg bo q Rp dqo o d bn0 j R qd qc h m Nt lt hbn0 hok hNt
  wp_start as ⟨Hdb, HRp, #HPath, #Hbo, Hopts, #Hlgr, #Hlg, #Hzl, #Hos, #Hsi, Hp, Hperm, Hn⟩
  obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := ne.ok
  have hfne : FsNoErr := fsNoErr_of Sio hino hpS
  ihave ⟨Hp, %hd⟩ := cdt_osPathS_cleanAbs R d (DFrac.own qd) j $$ Hp
  obtain ⟨hdne, hdl⟩ := cdt_cleanAbs_last hd
  ihave #Hospkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  ihave #Hfppkg : isPkgInit (PROP := IProp GF) pkg_id.path.filepath $$ []
  · iPkgInit
  ihave #Hbbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt $$ []
  · iPkgInit
  wp_method_call; wp_call
  try wp_auto
  -- `filepath.Dir(b.db.Path())`: the directory `d`
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType go_etcd_io.bbolt.DB.ty) (m := go!"Path")]
  wp_apply HPath $$ HRp as HRp
  try wp_auto
  wp_apply hDir (child d bn0) as %pd %hpd
  rw [cdt_dir_child hd hbn0] at hpd
  subst pd
  try wp_auto
  wp_apply (cdt_temp hCT hWith hX d R j qd qc h m hdne hdl)
    $$ [$Hospkg $Hos $Hsi $Hp $Hperm $Hn] as %tf %err ⟨Hp, Hperm, Hres⟩
  icases Hres with (⟨%k, %fd, %i, %hres, Hpick, Hm, Hf, Hfd⟩ | ⟨⟨%herr, %hf⟩, #Hfmt, Hn⟩)
  rotate_left
  · -- `CreateTemp` failed: `nil, "", err`
    subst hf
    cases err with
    | nil => exact absurd rfl herr
    | ok ei =>
    try wp_auto
    iapply HΦ
    iframe Hdb HRp Hopts Hp Hperm
    iright
    isplitr
    · ipureintro; exact herr
    iframe Hfmt Hn
  obtain ⟨rfl, hk, hfd, hfit⟩ := hres
  iunfold tmpPicked at Hpick
  icases Hpick with ⟨%h', %h2, %hcur, Hb, Hr, %hnd⟩
  ipersist temp
  iunfold bbolt.optsAtNoErr at Hopts
  icases Hopts with ⟨%v0, Hv0, %hv0⟩
  try wp_auto
  -- `temp.Name()`: the path
  wp_apply hName $$ Hf as Hf
  try wp_auto
  -- `bolt.Open(tdbp, 0o600, &options)`, at the holder `file` (the closure returns `temp`)
  have hbn : NameOk (os.tmpName go!"db.tmp.*" k) := os.tmpName_nameOk _ _ (by decide) (by decide)
  have hO := hOpen (bbolt.OpenHold.file false tf fd i) Nt lt R d (os.tmpName go!"db.tmp.*" k) (DFrac.own qd) j qc
    h' (W32 384) options_ptr (DFrac.own 1) { o with openFile := func.nil, mlock := false } ∅ hbn (by decide)
    ⟨hcur, hfd⟩
  dsimp only [bbolt.openHold, bbolt.openOpts, bbolt.openOut, bbolt.openGot, bbolt.openFits] at hO
  ihave Hfh := bbolt.fileHoldsM_new i $$ Hm
  rw [cdt_openFd]
  wp_apply hO $$ [$Hbbpkg $Hos $Hsi $Hp $Hperm $Hf $Hfd $Hfh options] as %tmpdb %err2
    ⟨Hopts, Hp, Hperm, %oc, %hoc, Hres⟩
  · isplitr
    · ipureintro; exact hNt
    isplitl [options]
    · iexists _
      iframe options
      isplitr
      · ipureintro
        refine ⟨⟨hv0.1.1, hv0.1.2.1, rfl, hv0.1.2.2.2.1, rfl, hv0.1.2.2.2.2.2⟩, hv0.2, fun h => absurd h (by decide), ?_⟩
        intro h; injection h with _ _ h3; try cases h3
      iunfold bbolt.ofRet
      iintro !> %p %fl %m %Φ' !> - HΦ'
      wp_auto
      iapply HΦ'
      itrivial
    isplitr
    · ipureintro; exact ⟨hok.1, hok.2.1, rfl, rfl, hok.2.2.1, hok.2.2.2⟩
    iexact Hlgr
  subst hoc
  icases Hres with (⟨%He, %γt, %i', %hg, #Hdbt, #Hino, ⟨Hst, Hcl, Hwr, -⟩⟩ | %Hbad)
  rotate_left
  · exact (Hbad.2 (fun J hJ => by rw [hcur] at hJ; cases hJ)).elim (absurd hfne) (absurd hfit)
  subst He
  obtain ⟨hns, hlv, hci, -⟩ := hg
  have hii : i = i' := by
    have h1 : h'.cur !! os.tmpName go!"db.tmp.*" k = some (.file i') := hci
    exact (Node.file.inj (Option.some.inj (h1.symm.trans hcur))).symm
  subst hii
  icases (bbolt.boltState_eq_V γt 1 ∅).1 $$ Hst with ⟨%ν, Hst⟩
  try wp_auto
  iapply HΦ
  iframe Hdb HRp Hp Hperm
  isplitl [Hv0]
  · iunfold bbolt.optsAtNoErr; iexists v0; iframe Hv0; ipureintro; exact hv0
  ileft
  isplitr
  · ipureintro; rfl
  iexists os.tmpName go!"db.tmp.*" k, γt, i, ν, h', h2
  iframe Hdbt Hino Hcl Hwr Hst Hb Hr
  ipureintro; exact ⟨⟨rfl, cdt_tmpName k hk, hbn, hfit, hcur, hns, hlv⟩, hnd⟩

end proof
end EtcdGrove
end Perennial
