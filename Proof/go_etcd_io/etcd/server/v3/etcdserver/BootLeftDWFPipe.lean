/- Lean-first (no Rocq counterpart).

**Case (D)'s data pipeline over the draft** (#85, F12 (D1), bdD3, 2026-12-10; `BootLeftDWF.lean`):
`TouchDirAll(cfg.MemberDir())` and `bootstrapSnapshot(cfg)` on (D)'s data side as the draft gives it
(`bootLeft.dataAreaLeftAD`, through the bridge `bootLeft.dWF.law`), carrying `db`'s file (any `P`, here
`bootLeft.dbLeftD cl`) to the backend file's side (`bootLeft.sFx0D`). The proofs are `bootLeft.touchMember_area`'s
(`BootLeftTouchMS.lean`) and `bootLeft.snapS_law_holds`'s (`BootLeftSnapS.lean`) at their found-directory arms (at
(D) `member` and `member/snap` exist: `dataAreaLeftA … true`'s absent arms are `False`), with `dbLeft … true` replaced
by `P`; `bootLeft.touchMSL_law_holds` and `bootLeft.snapL_holds` give the laws in every case. Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftDWF
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftTouchMS
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftSnapS

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section touch
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`TouchDirAll(lg, cfg.MemberDir())` on (D)'s data side, `db`'s file `P`** (`bootLeft.touchMember_area`'s
present arm): an error, or the data directory with its member directory (`bootLeft.dataMemFP P`). -/
theorem bootLeft.touchMember_areaP
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (lg : Loc) (a : WalA GF) (P : Fs.Ino → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        bootLeft.dataAreaLeftAP P a cfg.DataDir' }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg))
        (Val #(path.joinModel [cfg.DataDir', go!"member"])))
    {{ (err : GoInterface), RET #err;
        ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨
        ⌜err = interface.nil⌝ ∗ ⌜∃ jd, (cfg.DataDir', jd) ∈ a.R ∧ cfg.DataDir' ≠ a.r⌝ ∗
          (letI := a.ext; letI := a.semOk; letI := a.has;
            bootLeft.dataMemFP P a.R a.r cfg.DataDir') }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, Hd⟩ HΦ
  iunfold bootLeft.dataAreaLeftAP at Hd
  icases Hd with ⟨%jd, %h, %hp, Hd⟩
  obtain ⟨hdR, hdr, hcl, hlen⟩ := hp
  letI := a.ext; letI := a.semOk; letI := a.has
  icases Hd with ⟨#Hos, #Hsh, #Hab, Hp, Hperm, Hn, Hleft⟩
  iunfold bootLeft.dataLeftP at Hleft
  icases Hleft with ⟨%hnames, Htl, Hmem⟩
  have hmch := bootSnap.memberDir_child hcl
  have hmlen : (Fs.child cfg.DataDir' go!"member").length < 2 ^ 60 := by
    simp [Fs.child, slashB]; omega
  rw [hmch]
  imod Fs.osNames_splitAt a.R jd go!"member" h CoPset.subseteq_top $$ Hsh Hn with ⟨Hm, Hrest⟩
  icases Hmem with ⟨%jm, %hm, %hjm, Hnm, Hml⟩
  -- `member` present: probed (`.dir`), the spine extended to it
  iunfold bootLeft.memberLeftP at Hml
  icases Hml with ⟨%hmnames, Hmt, Hsnap⟩
  have hjm1 : (h.restrict jd (.only [go!"member"])).cur !! go!"member" = some (.dir jm) := by
    rw [bootLeft.restrict_cur (by simp [Fs.NameSet.Mem])]; exact hjm
  ihave HpJ := Fs.osPathS_child a.R cfg.DataDir' go!"member" (DFrac.own 1) jd jm _ bootFs.nameOk_member hjm1
    $$ Hp Hm
  imod Fs.osPathS_root a.R cfg.DataDir' jd (DFrac.own 1) hdR CoPset.subseteq_top $$ Hsh with Hpd
  icases Fs.osCallPerm_child a.R cfg.DataDir' go!"member" _ jd 1 $$ Hpd Hperm with ⟨Hpd, Hperm⟩
  ihave Htmp : WalFs.tmpEnt (GF := GF) (hm.cur !! go!".touch") $$ [Hmt]
  · iunfold touchLeft at Hmt
    icases Hmt with (%hn | ⟨%i, %hi, Hf⟩)
    · rw [hn]; unfold WalFs.tmpEnt; iempintro
    · rw [hi]; unfold WalFs.tmpEnt; iexact Hf
  icases (Fs.osNames_join jm (.except []) _ _ hm (Qp.half_add_half 1)).2 $$ Hnm with ⟨Hq, Hr⟩
  ihave #HL := osNamesLend_own (GF := GF) jm (.except []) (1 : Qp).half (touchOk jm)
  imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
  have hT1 := hT lg a.R (Fs.child cfg.DataDir' go!"member") (.dir jm 0) (DFrac.own 1) 1 (.except [])
    (1 : Qp).half (1 : Qp).half hm
    (fun h' => Fs.osNames jm (.except []) (DFrac.own (1 : Qp).half) h') (fun _ _ => iprop(emp)) hmlen
    (Qp.half_add_half 1) (by simp [Fs.NameSet.Mem])
  simp only [TouchAt.ino, TouchAt.base] at hT1
  iapply wp_fupd
  wp_apply hT1 $$ [HpJ Hperm Hq Hr Htmp]
  · iframe; iframe #
  iintro %err ⟨#Hfe, HpJ, Hperm, %hm', Hq, Hr, -, %hTn', -⟩
  cases err with
  | ok e =>
    imodintro
    iapply HΦ
    ileft
    isplitr
    · ipureintro; intro hc; cases hc
    iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
  | nil =>
    ihave HM := (Fs.osNames_join jm _ _ _ hm' (Qp.half_add_half 1)).1 $$ [Hq Hr]
    · iframe
    have ht : hm'.cur !! go!".touch" = none := hTn'.1 rfl
    have hcur : ∀ c, c ≠ go!".touch" → hm'.cur !! c = hm.cur !! c := hTn'.2
    icases Fs.osCallPerm_unchild a.R cfg.DataDir' go!"member" _ jd 1 $$ Hpd Hperm with ⟨Hpd, Hperm⟩
    icases Fs.osPathS_unchild a.R cfg.DataDir' go!"member" jd jm 1 1 bootFs.nameOk_member $$ [HpJ Hpd]
      with ⟨%h3, -, Hm3, %hm3⟩
    · iframe
    imod Fs.osNames_mergeAt a.R jd go!"member" h3 _ CoPset.subseteq_top $$ Hsh Hm3 Hrest
      with ⟨%hn, Hn, %hmrg⟩
    imod Fs.osPathS_root a.R cfg.DataDir' jd (DFrac.own 1) hdR CoPset.subseteq_top $$ Hsh with Hpd
    obtain ⟨hcm, hco⟩ := bootLeft.mergeAt_cur hmrg.1 hmrg.2.1
    have hco' : ∀ b, b ≠ go!"member" → hn.cur !! b = h.cur !! b := fun b hb => by
      rw [hco b hb, bootLeft.restrict_cur (by simp [Fs.NameSet.Mem, hb])]
    imodintro
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; exact ⟨jd, hdR, hdr⟩
    iunfold bootLeft.dataMemFP
    iexists jd, hn, jm, hm'
    isplitr
    · ipureintro
      refine ⟨hdR, hdr, hcl, hlen, fun b hb => ?_, by rw [hcm]; exact hm3, fun b hb => ?_, ht⟩
      · by_cases hbm : b = go!"member"
        · subst hbm; simp
        · rw [hco' b hbm] at hb; exact hnames b hb
      · by_cases hbt : b = go!".touch"
        · subst hbt; simp
        · rw [hcur b hbt] at hb; exact hmnames b hb
    iframe Hos Hsh Hab Hpd Hperm Hn HM
    isplitl [Htl]
    · iapply bootLeft.touchLeft_congr (hco' _ (by decide)) $$ Htl
    rw [hcur go!"snap" (by decide)]
    iexact Hsnap

/-- **`bootLeft.touchM.law` in every case, (D) over the draft** (`bootLeft.touchMS_law_holds` with (D)'s data side
through the bridge `bootLeft.dWF.law`). -/
theorem bootLeft.touchMSL_law_holds
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (hB : bootLeft.dWF.law (GF := GF)) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) :
    bootLeft.touchM.law cfg (wal.bootResLeftD (GF := GF) cfg) (bootLeft.sFw cfg) (bootLeft.sFsnL cfg cl) := by
  intro lg
  iintro %Φ ⟨#Hpkg, #Hlg, Hb⟩ HΦ
  iunfold wal.bootResLeftD at Hb
  icases Hb with ⟨%hw, Hma⟩
  icases (memberAreasLeft_split cfg.DataDir') $$ Hma with ⟨%a, %c, Hw, Hd⟩
  by_cases hc : c = .tornD
  · subst hc
    simp only [bootLeft.walSideC, bootLeft.LCase.isBlank]
    ihave H := hB cl a cfg.DataDir' $$ [Hw Hd]
    · isplitl [Hw]
      · iexact Hw
      · iexact Hd
    icases H with ⟨Hw, Hd⟩
    iunfold bootLeft.dataAreaLeftAD at Hd
    wp_apply (bootLeft.touchMember_areaP hT cfg lg a
        (letI := a.ext; letI := a.semOk; letI := a.has; bootLeft.dbLeftD cl)) $$ [Hd] as %err Hr
    · iframe Hd; iframe #
    iapply HΦ
    icases Hr with (H | ⟨%he, %hjd, Hd⟩)
    · ileft; iexact H
    iright
    isplitr
    · ipureintro; exact he
    iexists (a, bootLeft.LCase.tornD)
    simp only [bootLeft.sFw, bootLeft.sFsnL, bootLeft.sFsnD, bootLeft.walSideC]
    isplitl [Hw]
    · isplitr
      · ipureintro; exact hw
      isplitr
      · ipureintro; exact hjd
      iexact Hw
    iexact Hd
  · have e : bootLeft.sFsnL cfg cl (a, c) = bootLeft.sFsn cfg (a, c) := by
      cases c <;> first | rfl | exact absurd rfl hc
    wp_apply (bootLeft.touchMember_area hT cfg lg a _) $$ [Hd] as %err Hr
    · iframe Hd; iframe #
    iapply HΦ
    icases Hr with (H | ⟨%he, %hjd, Hd⟩)
    · ileft; iexact H
    iright
    isplitr
    · ipureintro; exact he
    iexists (a, c)
    rw [e]
    simp only [bootLeft.sFw, bootLeft.sFsn]
    isplitl [Hw]
    · isplitr
      · ipureintro; exact hw
      isplitr
      · ipureintro; exact hjd
      iexact Hw
    iexact Hd

end touch

/-! ### `bootstrapSnapshot` -/

section tail
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt]

/-- **The snapshot directory after `bootstrapSnapshot`, carved** (both cases of `bootLeft.snapS_law_holds`): from the
member directory's half spine and call permission, half its claim on `snap` (naming `J`), the whole claim on `J`'s
names (`.touch` naming nothing, at most `db` else, `db` with its leftover) and a commit bound `n`, with either the
spec's C1 (a) bound (a new directory) or the crash facts (a found one): every index's name free in every crash
(`snapFreeAll`), the program's right to the directory (`snap.snapDirOwn`) and `db`'s claim (`bootLeft.dbSideF`). -/
theorem bootLeft.snapTailP (ne : backend.FsNoErrAll) (hfs : backend.theFs GF = some ⟨S, ok, has, ne⟩)
    (R : Fs.Roots) (dd : GoString) (jm J : Fs.Ino) (hm' hJ : Fs.NamesH) (n : Nat) (P : Fs.Ino → IProp GF)
    (hd : Fs.DirFits dd) (hclm : cleanAbsPath (path.joinModel [dd, go!"member"]))
    (hJ1 : hm'.cur !! go!"snap" = some (.dir J)) (hJt : hJ.cur !! go!".touch" = none)
    (hJo : ∀ b, (hJ.cur !! b).isSome → b ∈ [go!".touch", go!"db"])
    (hcr : (∀ xe ∈ hJ.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n) ∨ bootLeft.snapP J hJ) :
    ⊢ Fs.osInv (GF := GF) -∗ Fs.osSharedInv R -∗ Fs.osCommitLb n -∗
      Fs.osPathS R (path.joinModel [dd, go!"member"]) (DFrac.own (1 : Qp).half) jm -∗
      Fs.osCallPerm (Fs.callKey R (path.joinModel [dd, go!"member"])) (1 : Qp).half -∗
      Fs.osNames jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) hm' -∗
      Fs.osNames J (.except []) (DFrac.own 1) hJ -∗
      (⌜hJ.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜hJ.cur !! go!"db" = some (.file i)⌝ ∗ P i) ={⊤}=∗
      snapFreeAll (snap.snapDBPath (config.snapDirOf dd)) ∗
      snap.snapDirOwn (snap.snapDBPath (config.snapDirOf dd)) ∗
      bootLeft.dbSideFP P (config.snapDirOf dd) := by
  have hsd := bootSnap.snapDirOf_child hclm
  simp only [snapFreeAll, backend.fileFreeDur, snap.snapDirOwn, snap.snapDirOwnAt, backend.onFs_some hfs]
  iintro #Hinv #Hsh #Hlb HpM HcM Hs HJ Hdb
  icases Fs.osCallPerm_child R _ go!"snap" _ jm (1 : Qp).half $$ HpM HcM with ⟨HpM, Hc⟩
  ihave HpJ := Fs.osPathS_child R _ go!"snap" (DFrac.own (1 : Qp).half) jm J hm' bootSnap.nameOk_snap hJ1 $$ HpM Hs
  rw [← hsd]
  have hsP := (Fs.osPathS_frac (GF := GF) R (config.snapDirOf dd) (1 : Qp).half.half (1 : Qp).half.half J).1
  rw [Qp.half_add_half] at hsP
  icases hsP $$ HpJ with ⟨HpJ, HpJ2⟩
  have hsC := (Fs.osCallPerm_split (GF := GF) (Fs.callKey R (config.snapDirOf dd)) (1 : Qp).half.half
    (1 : Qp).half.half).1
  rw [Qp.half_add_half] at hsC
  icases hsC $$ Hc with ⟨Hc, Hc2⟩
  imod Fs.osNames_splitAt R J go!"db" hJ CoPset.subseteq_top $$ Hsh HJ with ⟨Hd, Hr⟩
  -- `db`'s claim, with its leftover
  ihave Hdbs : bootLeft.dbSideFP (GF := GF) P (config.snapDirOf dd) $$ [Hd HpJ2 Hc2 Hdb]
  · unfold bootLeft.dbSideFP
    iexists R, DFrac.own (1 : Qp).half.half, J, (1 : Qp).half.half, hJ.restrict J (.only [go!"db"])
    iframe Hinv Hsh HpJ2 Hc2 Hd
    rw [bootLeft.restrictCur (by simp [Fs.NameSet.Mem])]
    iexact Hdb
  iframe Hdbs
  have hl : snap.snapDirNames = go!"db" :: snap.allW64.map snap.snapDBName := rfl
  have hnd := List.nodup_cons.1 (hl ▸ bootSnap.snapNames_nodup)
  have hok : ∀ b ∈ snap.allW64.map snap.snapDBName, NameOk b ∧ Fs.PathFits (Fs.child (config.snapDirOf dd) b) :=
    fun b hb => bootSnap.snapNames_ok hd b (hl ▸ List.mem_cons_of_mem _ hb)
  have hX : ∀ b ∈ snap.allW64.map snap.snapDBName, b ∉ [go!"db"] := fun b hb hm => by
    rw [List.mem_singleton] at hm; subst hm; exact hnd.1 hb
  have hnt : ∀ b ∈ snap.allW64.map snap.snapDBName, b ≠ go!".touch" :=
    fun b hb => bootSnap.touch_not_snapName b (hl ▸ List.mem_cons_of_mem _ hb)
  have hsn : [go!"db"] ++ snap.allW64.map snap.snapDBName = snap.snapDirNames := rfl
  -- the index names carved, the rest's crash facts
  ihave Hcarve : iprop(|={⊤}=> ([∗list] b ∈ snap.allW64.map snap.snapDBName,
        backend.fileFreeDurF (Fs.child (config.snapDirOf dd) b)) ∗
      ∃ (q' qc' : Qp) (h' : Fs.NamesH), Fs.osPathS R (config.snapDirOf dd) (DFrac.own q') J ∗
        Fs.osCallPerm (Fs.callKey R (config.snapDirOf dd)) qc' ∗
        Fs.osNames J (.except snap.snapDirNames) (DFrac.own 1) h' ∗
        ⌜∀ (b : GoString), (Fs.NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" →
          ∀ K : Nat → Prop, (∀ xe ∈ h'.ents, xe.1 < n → K xe.1) → ∀ J' : Fs.Ino, h'.valAfter J K b ≠ some (.dir J')⌝ ∗
        ⌜∀ (b : GoString), (Fs.NameSet.except snap.snapDirNames).Mem b →
          ∀ K : Nat → Prop, (∀ xe ∈ h'.ents, xe.1 < n → K xe.1) → h'.valAfter J K b ≠ none → b.length ≤ 255⌝)
      $$ [HpJ Hc Hr]
  · rcases hcr with hA | hP
    · imod bootSnap.carveFree R (config.snapDirOf dd) J ⊤ CoPset.subseteq_top n (snap.allW64.map snap.snapDBName)
        [go!"db"] (1 : Qp).half.half (1 : Qp).half.half (hJ.restrict J (.except [go!"db"])) hnd.2 hX hok
        (bootLeft.restDb_none hJt hJo)
        (fun xe hxe b hb hw => by
          obtain ⟨xe', hxe', h1, h2, -⟩ := bootSnap.ents_of_restrict hxe
          rw [← h1]; exact hA xe' hxe' b (hnt b hb) (h2 ▸ hw))
        $$ Hinv Hsh Hlb HpJ Hc Hr with ⟨Hl, %q', %qc', %h', Hp', Hc', Hn', %hc', %he'⟩
      rw [hsn]
      imod Fs.osNames_histCoh R J (.except snap.snapDirNames) (DFrac.own 1) h' CoPset.subseteq_top $$ Hsh Hn'
        with ⟨Hn', %hcoh⟩
      have hv : ∀ (b : GoString), (Fs.NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" →
          ∀ K : Nat → Prop, (∀ xe ∈ h'.ents, xe.1 < n → K xe.1) → h'.valAfter J K b = none := by
        intro b hb ht K hK
        rw [bootSnap.valAfter_committed hcoh hb (fun xe hxe hw => by
          obtain ⟨xe1, hxe1, h1, h2⟩ := he' xe hxe
          obtain ⟨xe2, hxe2, h3, h4, -⟩ := bootSnap.ents_of_restrict hxe1
          rw [← h1, ← h3]; exact hA xe2 hxe2 b ht (h4 ▸ h2 ▸ hw)) K hK]
        exact hc' b
      imodintro
      iframe Hl
      iexists q', qc', h'
      iframe Hp' Hc' Hn'
      ipureintro
      refine ⟨(fun b hb ht K hK J' h => by rw [hv b hb ht K hK] at h; cases h), fun b hb K hK hne => ?_⟩
      by_cases ht : b = go!".touch"
      · subst ht; decide
      · exact absurd (hv b hb ht K hK) hne
    · imod bootLeft.carveFreeV R (config.snapDirOf dd) J ⊤ CoPset.subseteq_top n
        (snap.allW64.map snap.snapDBName) [go!"db"] (1 : Qp).half.half (1 : Qp).half.half
        (hJ.restrict J (.except [go!"db"])) hnd.2 hX hok
        (fun b _ => bootLeft.restDb_none hJt hJo b)
        (fun b hb K => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
          rw [Fs.NamesH.valAfter_restrict _ _ (.except [go!"db"]) _ _ (hX _ hb)]
          exact hP.2.2 i K)
        $$ Hinv Hsh Hlb HpJ Hc Hr with ⟨Hl, %q', %qc', %h', Hp', Hc', Hn', %hv'⟩
      rw [hsn] at hv'
      rw [hsn]
      have hv : ∀ (b : GoString), (Fs.NameSet.except snap.snapDirNames).Mem b → ∀ K : Nat → Prop,
          h'.valAfter J K b = hJ.valAfter J K b := by
        intro b hb K
        rw [hv' b hb K, Fs.NamesH.valAfter_restrict]
        intro hm
        exact hb (hl ▸ List.mem_cons.2 (Or.inl (List.mem_singleton.1 hm)))
      imodintro
      iframe Hl
      iexists q', qc', h'
      iframe Hp' Hc' Hn'
      ipureintro
      refine ⟨(fun b hb ht K _ J' => by rw [hv b hb K]; exact hP.1 b K J' hb ht), fun b hb K _ hne => ?_⟩
      by_cases ht : b = go!".touch"
      · subst ht; decide
      · rw [hv b hb K] at hne; exact hP.2.1 b K hb ht hne
  imod Hcarve with ⟨Hl, %q', %qc', %h', Hp', Hc', Hn', %hnd', %hlen'⟩
  rw [BigSepL.bigSepL_map]
  simp only [bootSnap.snapDBPath_child]
  icases bootSnap.sepL_toMap (fun i => backend.fileFreeDurF (GF := GF) (Fs.child (config.snapDirOf dd) (snap.snapDBName i)))
    snap.allW64 bootSnap.allW64_nodup $$ Hl with ⟨%F, %hF, HF⟩
  imodintro
  isplitl [HF]
  · iexists F
    iframe HF
    ipureintro
    intro i
    exact (hF i).2 (bootSnap.mem_allW64 i)
  iexists J, h', config.snapDirOf dd, R, q', qc', n
  iframe Hinv Hsh Hp' Hc' Hn' Hlb
  ipureintro
  exact ⟨rfl, hnd', hlen'⟩

end tail

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootLeft.snap.law` at (D) over the draft** (`bootLeft.snapS_law_holds`'s found-directory arm, `db`'s file
`bootLeft.dbLeftD cl`). -/
theorem bootLeft.snapSD_holds (hS : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (hC : bootFs.fsCtx.law (GF := GF)) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster)
    (a : WalA GF) (hlen0 : cfg.DataDir'.length < 2 ^ 60) (hfits : Fs.DirFits cfg.DataDir') :
    bootLeft.snap.law cfg (bootLeft.sFsnD cfg cl a) (bootLeft.sFx0D cfg cl a) := by
  obtain ⟨ne, hfs⟩ := bootFs.theFs_area hC a.ext a.semOk a.has
  letI := a.ext; letI := a.semOk; letI := a.has
  simp only [bootLeft.sFsnD, bootLeft.dataMemFP, bootLeft.sFx0D]
  iintro %Φ ⟨#Hpkg, #Hzlg, Hd⟩ HΦ
  icases Hd with ⟨%jd, %h, %jm, %hm, %hp, #Hinv, #Hsh, #Hab, Hp, Hperm, Hn, Htl, Hnm, Hsnap⟩
  obtain ⟨hdR, hdr, hcl, hlen, hnames, hjm, hmnames, hmt⟩ := hp
  have hmch := bootSnap.memberDir_child hcl
  have hclm : cleanAbsPath (path.joinModel [cfg.DataDir', go!"member"]) := by
    rw [hmch]; exact bootFs.cleanAbsPath_child hcl bootFs.pathElemOk_member
  have hmlen : (path.joinModel [cfg.DataDir', go!"member"]).length < 2 ^ 60 := by
    rw [hmch]; simp [Fs.child, slashB]; omega
  -- the member directory's spine and call permission, from the data directory's claim on `member`
  imod Fs.osNames_splitAt a.R jd go!"member" h CoPset.subseteq_top $$ Hsh Hn with ⟨Hm, Hrest⟩
  have hjm1 : (h.restrict jd (.only [go!"member"])).cur !! go!"member" = some (.dir jm) := by
    rw [bootLeft.restrictCur (by simp [Fs.NameSet.Mem])]; exact hjm
  imod Fs.osPathS_root a.R cfg.DataDir' jd (DFrac.own 1) hdR CoPset.subseteq_top $$ Hsh with Hpd
  icases Fs.osCallPerm_child a.R cfg.DataDir' go!"member" _ jd 1 $$ Hpd Hperm with ⟨Hpd, Hperm⟩
  ihave HpM := Fs.osPathS_child a.R cfg.DataDir' go!"member" (DFrac.own 1) jd jm _ bootFs.nameOk_member hjm1
    $$ Hp Hm
  -- the data directory's probe's claim (its `restartDir`)
  imod Fs.osNames_split a.R jd (.except [go!"member"]) [go!".touch"] _ CoPset.subseteq_top $$ Hsh Hrest
    with ⟨Hdt, -⟩
  have hb1 : (Fs.NameSet.except [go!"member"]).inter [go!".touch"] = .only [go!".touch"] := by decide
  rw [hb1]
  have hdtc : ((h.restrict jd (.except [go!"member"])).restrict jd (.only [go!".touch"])).cur !! go!".touch" =
      h.cur !! go!".touch" := by
    rw [bootLeft.restrictCur (by simp [Fs.NameSet.Mem]), bootLeft.restrictCur (by simp [Fs.NameSet.Mem])]
  -- the member directory's claims: `snap` (lent to the call) and `.touch` (its `restartDir`)
  imod Fs.osNames_splitAt a.R jm go!"snap" hm CoPset.subseteq_top $$ Hsh Hnm with ⟨Hs, Hmr⟩
  imod Fs.osNames_split a.R jm (.except [go!"snap"]) [go!".touch"] _ CoPset.subseteq_top $$ Hsh Hmr
    with ⟨Hmt, -⟩
  have hb2 : (Fs.NameSet.except [go!"snap"]).inter [go!".touch"] = .only [go!".touch"] := by decide
  rw [hb2]
  have hmtc : ((hm.restrict jm (.except [go!"snap"])).restrict jm (.only [go!".touch"])).cur !! go!".touch" =
      none := by
    rw [bootLeft.restrictCur (by simp [Fs.NameSet.Mem]), bootLeft.restrictCur (by simp [Fs.NameSet.Mem])]
    exact hmt
  rw [← hmch]
  -- the call, in each case; then the snapshot directory carved (`bootLeft.snapTail`)
  ihave HK : iprop(▷ ∀ ss : Loc, (snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
      snapFreeAll (snap.snapDBPath (config.snapDirOf cfg.DataDir')) ∗
      snap.snapDirOwn (snap.snapDBPath (config.snapDirOf cfg.DataDir')) ∗
      bootLeft.dbSideFP (bootLeft.dbLeftD cl) (config.snapDirOf cfg.DataDir') ∗
      Fs.osPathS a.R (path.joinModel [cfg.DataDir', go!"member"]) (DFrac.own (1 : Qp).half) jm ∗
      Fs.osCallPerm (Fs.callKey a.R (path.joinModel [cfg.DataDir', go!"member"])) (1 : Qp).half) -∗
      Φ #ss) $$ [HΦ Hpd Hdt Htl Hmt]
  · inext
    iintro %ss ⟨#Hss, Hfree, Hown, Hdbs, HpM, HpermM⟩
    have hsK := (Fs.osCallPerm_split (GF := GF) (Fs.callKey a.R (path.joinModel [cfg.DataDir', go!"member"]))
      (1 : Qp).half.half (1 : Qp).half.half).1
    rw [Qp.half_add_half] at hsK
    icases hsK $$ HpermM with ⟨Hck, Hckd⟩
    ihave Hckd : Fs.osCallPerm (Fs.callKey a.R (Fs.child cfg.DataDir' go!"member")) (1 : Qp).half.half $$ [Hckd]
    · iapply Fs.osCallPerm_congr _ (congrArg (Fs.callKey a.R) hmch) $$ Hckd
    icases Fs.osCallPerm_unchild a.R cfg.DataDir' go!"member" _ jd _ $$ Hpd Hckd with ⟨Hpd, Hckd⟩
    iapply HΦ
    simp only [srvRestartDirs, bootFs.restartDir, backend.onFs_some hfs]
    iframe Hss Hfree Hown Hdbs
    isplitl [Hpd Hckd Hdt Htl]
    · iexists a.R, jd, DFrac.own 1, ((h.restrict jd (.except [go!"member"])).restrict jd (.only [go!".touch"])),
        (1 : Qp).half.half
      isplitr
      · ipureintro; omega
      iframe Hinv Hsh Hab Hpd Hckd Hdt
      rw [hdtc]
      iunfold touchLeft at Htl
      iexact Htl
    iexists a.R, jm, DFrac.own (1 : Qp).half,
      ((hm.restrict jm (.except [go!"snap"])).restrict jm (.only [go!".touch"])), (1 : Qp).half.half
    isplitr
    · ipureintro; exact hmlen
    iframe Hinv Hsh Hab HpM Hck Hmt
    ileft; ipureintro; exact hmtc
  icases Hsnap with ⟨%js, %hs, %hsnapJ, HJs, Hsl⟩
  iunfold bootLeft.snapLeftP at Hsl
  icases Hsl with ⟨%hsn, Hst, Hsdb, %hnd, %hlen', %hidx⟩
  have hP := bootLeft.snapP_of_left hnd hlen' hidx
  ihave Hsdb' : iprop(⌜hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)⌝ ∗
      (⌜hs.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ bootLeft.dbLeftD cl i)) $$ [Hsdb]
  · icases Hsdb with (%h0 | ⟨%i, %hi, Hdl⟩)
    · isplitr
      · ipureintro; exact .inl h0
      ileft; ipureintro; exact h0
    · isplitr [Hdl]
      · ipureintro; exact .inr ⟨i, hi⟩
      iright; iexists i; iframe Hdl; ipureintro; exact hi
  icases Hsdb' with ⟨%hdbp, Hsdb⟩
  have hms1 : (hm.restrict jm (.only [go!"snap"])).cur !! go!"snap" = some (.dir js) := by
    rw [bootLeft.restrictCur (by simp [Fs.NameSet.Mem])]; exact hsnapJ
  ihave Htmp : WalFs.tmpEnt (GF := GF) (hs.cur !! go!".touch") $$ [Hst]
  · iunfold touchLeft at Hst
    icases Hst with (%hn | ⟨%i, %hi, Hf⟩)
    · rw [hn]; unfold WalFs.tmpEnt; iempintro
    · rw [hi]; unfold WalFs.tmpEnt; iexact Hf
  icases (Fs.osNames_join js (.except []) _ _ hs (Qp.half_add_half 1)).2 $$ HJs with ⟨HJq, HJr⟩
  icases (Fs.osNames_join jm (.only [go!"snap"]) _ _ _ (Qp.half_add_half 1)).2 $$ Hs with ⟨Hsq, Hsr⟩
  ihave #HL := bootLeft.lendFound (GF := GF) jm js
  have hS1 := hS cfg (.lent a.R jm 1 (hm.restrict jm (.only [go!"snap"])) (some (js, hs)) (1 : Qp).half
      (1 : Qp).half
      (fun h' => iprop(Fs.osNames jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) h' ∗
        ⌜h'.cur !! go!"snap" = some (.dir js)⌝))
      (fun J hJ => iprop(Fs.osNames J (.except []) (DFrac.own (1 : Qp).half) hJ ∗ ⌜bootLeft.snapP J hJ⌝)))
      hlen0 hfits
  simp only [backend.onFs_some hfs] at hS1
  iapply wp_fupd
  wp_apply hS1 $$ [HpM Hperm Hsq Hsr HJq HJr Htmp] as %ss ⟨#Hss, %hm', %J, %hJ, %n, %hpost, -, -, -, HpM,
      Hperm, Hsq, ⟨Hsr, -⟩, HJq, ⟨HJr, %hPJ⟩, #Hcm⟩
  · isimp only [bootSnapPre]
    iframe HpM Hperm Hsq Hsr HJq HJr Htmp; iframe #
    ipureintro
    exact ⟨Qp.half_add_half 1, hms1, ⟨hms1, hsn, hdbp⟩, hP⟩
  obtain ⟨hJ1, hJjs, -, -, -, hJt, hJo, hJdb⟩ := hpost
  have hJdb' : hJ.cur !! go!"db" = hs.cur !! go!"db" := hJdb
  ihave Hsm := (Fs.osNames_join jm _ _ _ hm' (Qp.half_add_half 1)).1 $$ [Hsq Hsr]
  · iframe
  ihave HJ := (Fs.osNames_join J _ _ _ hJ (Qp.half_add_half 1)).1 $$ [HJq HJr]
  · iframe
  have hsN := (Fs.osNames_frac (GF := GF) jm (.only [go!"snap"]) (1 : Qp).half (1 : Qp).half hm').1
  rw [Qp.half_add_half] at hsN
  icases hsN $$ Hsm with ⟨Hsm, -⟩
  have hsP := (Fs.osPathS_frac (GF := GF) a.R (path.joinModel [cfg.DataDir', go!"member"])
    (1 : Qp).half (1 : Qp).half jm).1
  rw [Qp.half_add_half] at hsP
  icases hsP $$ HpM with ⟨HpM, HpM2⟩
  have hsC := (Fs.osCallPerm_split (GF := GF) (Fs.callKey a.R (path.joinModel [cfg.DataDir', go!"member"]))
    (1 : Qp).half (1 : Qp).half).1
  rw [Qp.half_add_half] at hsC
  icases hsC $$ Hperm with ⟨Hperm, Hperm2⟩
  imod bootLeft.snapTailP ne hfs a.R cfg.DataDir' jm J hm' hJ n (bootLeft.dbLeftD cl) hfits hclm hJ1 hJt hJo
    (.inr hPJ) $$ Hinv Hsh Hcm HpM Hperm Hsm HJ [Hsdb] with ⟨Hfree, Hown, Hdbs⟩
  · rw [hJdb']; iexact Hsdb
  imodintro
  iapply HK
  iframe Hss Hfree Hown Hdbs HpM2 Hperm2
  -- the two directories' restart rows

/-- **`bootLeft.snap.law` in every case, (D) over the draft**. -/
theorem bootLeft.snapL_holds (hS : bootstrapSnapshot.spec (GF := GF) (hG := hG))
    (hC : bootFs.fsCtx.law (GF := GF)) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster)
    (hlen0 : cfg.DataDir'.length < 2 ^ 60) (hfits : Fs.DirFits cfg.DataDir') (p : bootLeft.Ix GF) :
    bootLeft.snap.law cfg (bootLeft.sFsnL cfg cl p) (bootLeft.sFx0L cfg cl p) := by
  obtain ⟨a, c⟩ := p
  cases c with
  | fresh => exact bootLeft.snapS_law_holds hS hC cfg (a, .fresh) hlen0 hfits
  | blank => exact bootLeft.snapS_law_holds hS hC cfg (a, .blank) hlen0 hfits
  | unnamed => exact bootLeft.snapS_law_holds hS hC cfg (a, .unnamed) hlen0 hfits
  | tornD => exact bootLeft.snapSD_holds hS hC cfg cl a hlen0 hfits

end law

end EtcdGrove
end Perennial
