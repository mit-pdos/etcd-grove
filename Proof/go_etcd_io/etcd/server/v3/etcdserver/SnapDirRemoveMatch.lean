/-
**`bootstrapSnapDirClean.spec`'s second triple: `RemoveMatchFile(lg, sd, mf)` over the prefix's handle** (F1 option 2,
phase B, 2026-12-04). `fileutil.RemoveMatchFile` (`client/pkg/fileutil/fileutil.go:176-205`): `Exist(sd)` (`os.Stat`),
`ReadDir(sd)`, then for each name `mf` accepts `os.Remove(filepath.Join(sd, name))`, collecting the names whose removal
failed (each logged with `lg.Error`), and a `fmt.Errorf` of them if any. Under the pinned claim (`snapPin`,
`SnapDirSteps.lean`): `sd`'s spine, call permission and a log bound out of the pinned invariant (`snapPin_shares`); the
names `ReadDir` returns are valid and at most 255 bytes (`fileutil.ReadDir.wp_snapPin`, `SnapDirReadDir.lean`, from
the claim's name-length fact), so `filepath.Join(sd, name)` fits the model's bound (the handle's `sd.length + 2 ^ 9 ≤
strings.joinMax`) and is `sd/name`; a name `mf` accepts is the claim's and not `.touch`, holding no directory (the
current entries' fact, `snapPin_cur`, kept by each removal), so `os.Remove.wp_proofSnapPin` (`SnapDirRemove.lean`) removes
it under the pin. The prefix's leftover `.touch` ownership (`touchOwn`) is unchanged: no removal touches `.touch`.
Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirReadDir
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirCleanTouch
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Spec.fmt.ErrorfStrs
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Proof.os.StatS
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapDirClean

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapSteps

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [backend.FsNoErrAll]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
-- (row 6b-2) the caller's publication capability, carried by the prefix's handle
variable {C : IProp GF}
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os.Assumptions]

/-- `os.Stat` of a directory, its result dropped (the form `fileutil.Exist.spec` takes). -/
theorem wp_statDir_errSnap (p : GoString) (R : Roots) (J : Ino) (dq : DFrac) (qc : Qp) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.Stat)) (Val #p))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R p dq J ∗
        osCallPerm (callKey R p) qc }} := by
  iintro %Φ Hpre HΦ
  wp_apply os.Stat.wp_proofDirS p R J dq qc $$ Hpre as %fi %err ⟨Hp, Hperm, -⟩
  iapply HΦ
  iframe

/-- A removal of a name other than `.touch` keeps the prefix's ownership of a leftover `.touch`. -/
theorem touchOwn_rm (h hc : NamesH) (b : GoString) (hok : rmOk h b hc) (hb : b ≠ go!".touch") :
    touchOwn (GF := GF) h ⊢ touchOwn hc := by
  have he : hc.cur !! go!".touch" = h.cur !! go!".touch" := hok.2.2 _ touch_Nsd (Ne.symm hb)
  unfold touchOwn
  rw [he]

/-- The current entries' no-directory fact, kept by a removal. -/
theorem curNoDir_rm (h hc : NamesH) (b : GoString) (hok : rmOk h b hc)
    (hnd : ∀ b', Nsd.Mem b' → b' ≠ go!".touch" → ∀ J', h.cur !! b' ≠ some (.dir J')) :
    ∀ b', Nsd.Mem b' → b' ≠ go!".touch" → ∀ J', hc.cur !! b' ≠ some (.dir J') := by
  intro b' hb' ht J'
  by_cases hbb : b' = b
  · subst hbb; exact hok.1 J'
  · rw [hok.2.2 b' hb' hbb]; exact hnd b' hb' ht J'

/-- See the file header: `RemoveMatchFile` under the pin. -/
theorem fileutil.RemoveMatchFile.wp_proofSnapPin
    (wp_Exist : go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Strings : sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Ext : filepath.Ext.spec (GF := GF) (hG := hG))
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG))
    (wp_ZString : zap.String.spec (GF := GF) (hG := hG))
    (wp_ZError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_LError : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (lg : Loc) (sd : GoString) (N : Namespace) (P : Ino → NamesH → IProp GF) (hP : PinOpenLaw N sd P)
    (mf : GoFunc) (J : Ino) (h : NamesH)
    (hlen : sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        P J h ∗ touchOwn h ∗
        □ (∀ s : GoString, {{ True }} (App (Val #mf) (Val #s))
            {{ (b : Bool), RET #b; ⌜b = true → s ∉ snap.snapDirNames ∧ s ≠ go!".touch"⌝ }}) }}
      (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile)) (Val #lg))
        (Val #sd)) (Val #mf))
    {{ (err : GoInterface), RET #err; ∃ hc, P J hc ∗ touchOwn hc }} := by
  wp_start as ⟨#Hlg, Hpin, Hto, #Hmf⟩
  wp_auto_lc 2
  iapply (wp_pin_shares _ _ rfl sd N P hP J h) $$ Hlc1 Hpin
  iintro Hpin #Hlb ⟨%R, %q, %qc, %n, #Hinv, #Hsi, Hp, Hperm, -, -⟩
  iapply (wp_pin_cur _ _ rfl sd N P hP J h) $$ Hlc2 Hpin
  iintro Hpin %hcur
  icases osPathS_cleanAbs_keep R sd (DFrac.own q) J $$ Hp with ⟨Hp, %hclean⟩
  ihave %hlgnn := zapLoggerOk_ne_null lg $$ Hlg
  simp only [hlgnn, decide_false]
  wp_auto
  wp_apply wp_Exist sd _ _ (wp_statDir_errSnap sd R J (DFrac.own q) qc) $$ [Hp Hperm] as %b ⟨%err, %hb, Hp, Hperm⟩
  · iframe; isplitl [] <;> iassumption
  subst hb
  by_cases he : err = GoInterface.nil
  rotate_left
  · rw [decide_eq_false he]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_apply wp_Errorf _ _ [interface.ok (interface.mk go.string #sd)] _ (DFrac.own 1) (fun _ => none) [⟨W8 115, false⟩]
        (by rfl) ⟨Or.inl (argWf_string _), trivial⟩ $$ [Hsl] as %e ⟨-, -, -⟩
    · iframe
      iapply fmt.bytesOwn_noLent
    try wp_auto
    iapply HΦ
    iexists h
    iframe
  rw [decide_eq_true he]
  wp_auto
  wp_apply fileutil.ReadDir.wp_snapPin wp_Strings wp_Ext sd N P hP J h R (DFrac.own q) qc hcur.2
      $$ [Hp Hperm Hpin] as %r %rerr ⟨Hp, Hperm, Hpin, Hres⟩
  · iframe; (repeat' isplitl []) <;> iassumption
  icases Hres with (⟨%rs, %hrd, Hr⟩ | %hrerr)
  rotate_left
  · cases rerr with
    | nil => exact absurd rfl hrerr
    | ok e =>
      wp_auto
      iapply HΦ
      iexists h
      iframe
  obtain ⟨rfl, hrs⟩ := hrd
  wp_auto
  ihave %Hrl := ownSlice_len _ _ _ $$ Hr
  ihave IH : iprop(∃ (j : w64) (fv : GoString) (e : GoInterface) (fsl : GoSlice) (ffs : List GoString)
        (hc : NamesH),
      "i" ∷ i_ptr ↦ j ∗ "fileName" ∷ fileName_ptr ↦ fv ∗ "err" ∷ err_ptr ↦ e ∗
      "rff" ∷ removeFailedFiles_ptr ↦ fsl ∗ "Hf" ∷ fsl ↦* ffs ∗
      "Hfc" ∷ ownSliceCap GoString fsl (DFrac.own 1) ∗
      "Hr" ∷ r ↦* rs ∗ "Hpin" ∷ P J hc ∗ "#Hlbc" ∷ osLogLb hc.next ∗
      "Hto" ∷ touchOwn hc ∗ "Hp" ∷ osPathS R sd (DFrac.own q) J ∗ "Hperm" ∷ osCallPerm (callKey R sd) qc ∗
      "%Hnd" ∷ ⌜∀ b, Nsd.Mem b → b ≠ go!".touch" → ∀ J', hc.cur !! b ≠ some (.dir J')⌝ ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.nat j ≤ rs.length⌝) $$ [i fileName err removeFailedFiles Hr Hpin Hto Hp Hperm]
  · iexists W64 0, _, _, slice.nil, [], h
    simp only [named]
    iframe
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    isplitl []
    · iexact Hlb
    ipureintro; exact ⟨hcur.1, by simp, by simp⟩
  wp_for IH
  obtain ⟨Hj0, Hjl⟩ := Hj
  wp_if_destruct
  · have hjl : sint.nat j < rs.length := by
      have : sint.Z j < sint.Z r.len := Hif
      word
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hj0, by word⟩)]
    obtain ⟨v, hv⟩ : ∃ v, rs[sint.nat j]? = some v := ⟨_, List.getElem?_eq_getElem hjl⟩
    have hvmem : v ∈ rs := List.mem_of_getElem? hv
    obtain ⟨hvok, hvlen⟩ := hrs v hvmem
    wp_apply wp_load_slice_index r (sint.Z j) rs (DFrac.own 1) v Hj0 $$ [Hr] as Hr
    · iframe; ipureintro; exact hv
    try wp_auto
    ihave #Hf1 := Hmf $$ %v
    wp_apply Hf1 as %bm %hbm
    by_cases hbmt : bm = true
    · subst hbmt
      obtain ⟨hvn, hvt⟩ := hbm rfl
      have hvN : Nsd.Mem v := hvn
      try wp_auto
      wp_apply wp_slice_literal (V := GoString) [sd, v]
      isplitr
      · ipureintro; rfl
      iintro %jsl ⟨Hjsl, -⟩
      try wp_auto
      wp_apply wp_Join _ [sd, v] _ (by simp [_root_.Perennial.strings.joinMax] at hlen ⊢; omega)
        $$ [$Hjsl] as %pth ⟨%hpth, -⟩
      rw [join_child hclean hvok] at hpth
      subst hpth
      try wp_auto
      wp_apply os.Remove.wp_proofSnapPin sd v N P hP J hc R (DFrac.own q) qc hvok hvN (Hnd v hvN hvt)
        $$ [Hp Hperm Hpin] as %rmerr ⟨-, Hp, Hperm, %hc2, Hpin, #Hlb2, %hrm⟩
      · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
      ihave Hto := touchOwn_rm hc hc2 v hrm hvt $$ Hto
      have Hnd2 := curNoDir_rm hc hc2 v hrm Hnd
      try wp_auto
      cases rmerr with
      | nil =>
        try wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, v, _, fsl, ffs, hc2
        simp only [named]
        iframe
        isplitl []
        · iassumption
        ipureintro; exact ⟨Hnd2, by word, by word⟩
      | ok e0 =>
        try wp_auto
        wp_apply wp_slice_literal (V := GoString) [v]
        isplitr
        · ipureintro; rfl
        iintro %sl1 ⟨Hsl1, -⟩
        wp_apply wp_slice_append $$ [$Hf $Hfc $Hsl1] as %fsl' ⟨Hf, Hfc, -⟩
        try wp_auto
        ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
        · iPkgInit
        wp_apply wp_ZString as %f1 -
        try wp_auto
        wp_apply wp_ZError as %f2 -
        try wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl2 ⟨-, -⟩
        try wp_auto
        wp_apply wp_LError
        · iframe #
        try wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, v, _, fsl', ffs ++ [v], hc2
        simp only [named]
        iframe
        isplitl []
        · iassumption
        ipureintro; exact ⟨Hnd2, by word, by word⟩
    · have hbf : bm = false := by simpa using hbmt
      subst hbf
      try wp_auto
      wp_for_post
      iframe
      iexists j + W64 1, v, e, fsl, ffs, hc
      simp only [named]
      iframe
      isplitl []
      · iassumption
      ipureintro; exact ⟨Hnd, by word, by word⟩
  · try wp_auto
    wp_if_destruct
    · try wp_auto
      iapply HΦ
      iexists hc
      iframe
    · try wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      wp_apply wp_Errorf _ _ [interface.ok (interface.mk (go.GoType.SliceType go.string) #fsl)] _ (DFrac.own 1)
        (fmt.lendStrs1 (interface.ok (interface.mk (go.GoType.SliceType go.string) #fsl)) ffs) [⟨W8 118, false⟩] (by rfl)
        ⟨Or.inr (Or.inl (by rw [fmt.lendStrs1_self]; rfl)), trivial⟩ $$ [Hsl Hf] as %e' ⟨-, -, -⟩
      · iframe Hsl
        iapply fmt.bytesOwn_lendStrs1 $$ Hf
      try wp_auto
      iapply HΦ
      iexists hc
      iframe

/-- **The second triple over the prefix's handle** (`bootstrapSnapDirClean.spec`): `RemoveMatchFile.wp_proofSnapPin` with the
handle (`snapDirPre`, `snapDirPre_pin`) opened to the pin and the leftover `.touch`'s ownership, and rebuilt at the
history the removals leave. -/
theorem bootstrapSnapDirClean.remove_holdsP
    (wp_Exist : go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Strings : sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Ext : filepath.Ext.spec (GF := GF) (hG := hG))
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG))
    (wp_ZString : zap.String.spec (GF := GF) (hG := hG))
    (wp_ZError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_LError : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (lg : Loc) (sd : GoString) (N : Namespace) (P : Ino → NamesH → IProp GF) (hP : PinOpenLaw N sd P)
    (Hd : IProp GF) (hHd : Hd ⊣⊢ ∃ J h, P J h ∗ snapTouchOwn h) (mf : GoFunc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        iprop(Hd ∗ ⌜sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝) ∗
        □ (∀ s : GoString, {{ True }} (App (Val #mf) (Val #s))
            {{ (b : Bool), RET #b; ⌜b = true → s ∉ snap.snapDirNames ∧ s ≠ go!".touch"⌝ }}) }}
      (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile)) (Val #lg))
        (Val #sd)) (Val #mf))
    {{ (err : GoInterface), RET #err;
        iprop(Hd ∗ ⌜sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝) }} := by
  wp_start_folded as ⟨#Hlg, ⟨Hpre, %hlen⟩, #Hmf⟩
  icases hHd.1 $$ Hpre with ⟨%J, %h, Hpin, Hto⟩
  ihave Hto := snapTouchOwn_to h $$ Hto
  wp_apply (fileutil.RemoveMatchFile.wp_proofSnapPin wp_Exist wp_Strings wp_Ext wp_Join wp_Errorf wp_ZString wp_ZError
      wp_LError lg sd N P hP mf J h hlen) $$ [Hpin Hto] as %err ⟨%hc, Hpin, Hto⟩
  · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  iapply HΦ
  isplitl
  · ihave Hto := snapTouchOwn_of hc $$ Hto
    iapply hHd.2
    iexists J, hc
    iframe
  ipureintro; exact hlen

/-- **The second triple over the prefix's handle** (`remove_holdsP` at `snapPin`). -/
theorem bootstrapSnapDirClean.remove_holds
    (wp_Exist : go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Strings : sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Ext : filepath.Ext.spec (GF := GF) (hG := hG))
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG))
    (wp_ZString : zap.String.spec (GF := GF) (hG := hG))
    (wp_ZError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_LError : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (lg : Loc) (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (mf : GoFunc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        iprop(snapDirPre sd γd img Rm C ∗ ⌜sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝) ∗
        □ (∀ s : GoString, {{ True }} (App (Val #mf) (Val #s))
            {{ (b : Bool), RET #b; ⌜b = true → s ∉ snap.snapDirNames ∧ s ≠ go!".touch"⌝ }}) }}
      (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile)) (Val #lg))
        (Val #sd)) (Val #mf))
    {{ (err : GoInterface), RET #err;
        iprop(snapDirPre sd γd img Rm C ∗ ⌜sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝) }} :=
  bootstrapSnapDirClean.remove_holdsP wp_Exist wp_Strings wp_Ext wp_Join wp_Errorf wp_ZString wp_ZError wp_LError lg sd
    snapDirN (snapPin sd γd img Rm C) (snapPin_openLaw sd γd img Rm) (snapDirPre sd γd img Rm C)
    (snapDirPre_pin sd γd img Rm) mf


/-- (I-S; Data/K1 lead 34, ledger "store-held mode, (d)") **The prefix's handle over a pin `P` of the directory `sd0`**:
the pinned claim at some `(J, h)` with the leftover probe file `snapTouchOwn h`, the directory's name `sd0` and its
length bound. `snapDirPre` is the `snapPin` instance's content; the born store's pin (`bornSnapPin`) is another. -/
def pinH (sd0 : GoString) (P : Ino → NamesH → IProp GF) :
    GoString → GName → (w64 → backend.Data → IProp GF) → (w64 → IProp GF) → IProp GF :=
  fun sd _ _ _ => iprop(⌜sd = sd0 ∧ sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝ ∗
    ∃ (J : Ino) (h : NamesH), P J h ∗ snapTouchOwn h)

/-- (I-S; Data/K1 lead 34) **The prefix's two triples at every pin's handle** (`bootstrapSnapDirClean.specAt (pinH sd0 P)`
for every pin law): what `bootstrapSnapshot`'s `.held` mode takes over a pin; `cleanPinSpec_holds`. -/
abbrev cleanPinSpec : Prop :=
  ∀ (sd0 : GoString) (N : Namespace) (P : Ino → NamesH → IProp GF), PinOpenLaw N sd0 P →
    bootstrapSnapDirClean.specAt (GF := GF) (hG := hG) (pinH sd0 P)

/-- (Data/K1 lead 34) `cleanPinSpec` from `touch_holdsP` and `remove_holdsP`. -/
theorem cleanPinSpec_holds
    (wp_Exist : go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Clean : filepath.Clean.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_CheckDirPermission : go_etcd_io.etcd.client.pkg.v3.fileutil.CheckDirPermission.spec (GF := GF)
      (hG := hG))
    (wp_ZError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hSync : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specErr errReadable (GF := GF) (hG := hG))
    (hSyncAbove : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specAboveRootErr errReadable (GF := GF) (hG := hG))
    (hStatAbove : os.Stat.specAboveRoot (GF := GF) (hG := hG))
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Abs : filepath.Abs.spec (GF := GF) (hG := hG))
    (wp_Close : os.File.Close.specErr errReadable (GF := GF) (hG := hG))
    (wp_Strings : sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Ext : filepath.Ext.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG))
    (wp_ZString : zap.String.spec (GF := GF) (hG := hG))
    (wp_LError : zap.Logger.Error.spec (GF := GF) (hG := hG)) :
    cleanPinSpec (GF := GF) (hG := hG) := by
  intro sd0 N P hP
  refine ⟨fun lg sd γd img Rm => ?_, fun lg sd γd img Rm mf => ?_⟩
  · iintro %Φ ⟨#Hpkg, #Hz, Hab, Hd⟩ HΦ
    iunfold pinH at Hd
    icases Hd with ⟨%hsd, Hd⟩
    obtain ⟨rfl, hlen⟩ := hsd
    wp_apply (bootstrapSnapDirClean.touch_holdsP wp_Exist wp_Clean wp_Dir wp_CheckDirPermission wp_ZError wp_Warn hSync hSyncAbove hStatAbove wp_Join wp_Abs wp_Close lg sd N P hP
        iprop(∃ (J : Ino) (h : NamesH), P J h ∗ snapTouchOwn h) .rfl) $$ [Hd Hab] as %err ⟨#Hrd, Hd, %hl⟩
    · iframe Hab Hd
      (repeat' isplitl []) <;> (first | iassumption | iPkgInit | (ipureintro; exact hlen))
    iapply HΦ
    isplitr
    · iexact Hrd
    iunfold pinH
    iframe Hd
    ipureintro; exact ⟨rfl, hl⟩
  · iintro %Φ ⟨#Hpkg, #Hz, Hd, #Hmf⟩ HΦ
    iunfold pinH at Hd
    icases Hd with ⟨%hsd, Hd⟩
    obtain ⟨rfl, hlen⟩ := hsd
    wp_apply (bootstrapSnapDirClean.remove_holdsP wp_Exist wp_Strings wp_Ext wp_Join wp_Errorf wp_ZString wp_ZError wp_LError lg sd N P hP
        iprop(∃ (J : Ino) (h : NamesH), P J h ∗ snapTouchOwn h) .rfl mf) $$ [Hd] as %err ⟨Hd, %hl⟩
    · iframe Hd
      (repeat' isplitl []) <;> (first | iassumption | iPkgInit | (ipureintro; exact hlen))
    iapply HΦ
    iunfold pinH
    iframe Hd
    ipureintro; exact ⟨rfl, hl⟩

end proof

end snapSteps
end EtcdGrove
end Perennial

end
