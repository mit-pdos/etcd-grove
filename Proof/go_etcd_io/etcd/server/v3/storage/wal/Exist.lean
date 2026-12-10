/-
`wal.Exist` over `fsExt`: the proof (W12 of `notes/wal-fsext-plan.md`; spec
`Spec/go_etcd_io/etcd/server/v3/storage/wal/Exist.lean`), over the callee hypotheses of
`ExistCallees.lean` and `WithExt.spec` (proved); `os.ErrNotExist`'s value from `os`'s package fact
(`os.errNotExist_of_pkgInit`, 2026-11-14). One core
(`wal.Exist.wp_core`), for any update `A` the start step runs on the invariant's contents (`hA`):
the AU committed unchanged (`wal.Exist.wp_proof`), or nothing (`wal.Exist.wp_specCreate`, what
`Create` uses). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ExistCallees
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.CreateCallees
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.WithExt
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ExistPin
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreatePure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreatePre

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os_sem : os.Assumptions]

/-- **`Exist`'s core** (see the file header): `A` in place of the client's update, `Lin` what the
start step gives of the WAL's state `od`; `false` only when there is no WAL. -/
theorem wal.Exist.wp_core (C : WalCodec) (Mr : WalMarshal)
    (wp_WithExt : go_etcd_io.etcd.client.pkg.v3.fileutil.WithExt.spec (GF := GF) (hG := hG))
    (wp_RDabs : fileutil.ReadDir.specAbsentIs (GF := GF) (hG := hG))
    (wp_RDchild : fileutil.ReadDir.specChildIs (GF := GF) (hG := hG))
    (R : Roots) (jr : Ino) (r dir nm : GoString) (qp : Qp) (A : IProp GF)
    (Lin : Option WalDur → IProp GF)
    (hA : ∀ s, ⊢ A -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      walInvBody (L := hG.goose_localGS) (W := W) C Mr R jr r s ={⊤ \ ↑walN}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      walInvBody (L := hG.goose_localGS) (W := W) C Mr R jr r s ∗ Lin (s.wal !! dir))
    (hin : InArea r dir nm) (hnmO : NameOk nm) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        WalFs.walAreaOk C Mr R jr r ∗ osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗
        WalFs.walUnlockedTok ∗ A }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
    {{ (b : Bool), RET #b; osPathS R r (DFrac.own qp) jr ∗
        ((⌜b = true⌝ ∗ walAreaRes jr) ∨ (⌜b = false⌝ ∗ WalFs.walAreaResFree jr nm)) ∗ osCallPerm (callKey R r) 1 ∗
        WalFs.walUnlockedTok ∗ ∃ od, Lin od ∗ ⌜b = false → od = none⌝ ∗
          ⌜od = none → FsNoErrAt dir → b = false⌝ }} := by
  wp_start as ⟨#Hok, Hp, Hres, Hperm, Hu, HA⟩
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, -, -, -, -, -, -, #Hfu, -, -, -, -, #Hos, -, -, #Hfp, #Hzp, -, -, -, -, -, -, -⟩
  try wp_auto
  wp_apply wp_WithExt as %g #Hg
  try wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  try wp_auto
  have hdc := dir_child hin
  subst hdc
  ihave #Hok' := Hok
  iunfold WalFs.walAreaOk at Hok'
  icases Hok' with ⟨#Hinv, #Hosi, #Hsi, %hrb0, %hrb1, -⟩
  have hrb := And.intro hrb0 hrb1
  iunfold walAreaRes at Hres
  icases Hres with ⟨%N, %h, %cl, %Wn, HN, Hsf, %a1, %a2, Hc, %a3, %a4⟩
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod walInv_existStartNc C Mr R jr r (child r nm) nm N h Wn A Lin hA hin (a1 nm hin.1)
    $$ Hinv Hsi Hnc HA HN Hsf Hu with ⟨Hnc, HN, Hsf, %od, HL, Hcase⟩
  iframe Hnc
  imodintro
  icases Hcase with (⟨%hc, Hu⟩ | ⟨%hc, %J, %X, %hj, %q1, %q2, %hn, %I, %hp, Hn1, Hsp, #Hk, Hl, Htf, Ho, HJ⟩)
  · obtain ⟨hod, hNnm, hnone, hnW⟩ := hc
    wp_apply wp_RDabs r nm _ [g] [go!".wal"] _ R jr _ 1 N _ h rfl hnmO hNnm hnone
      $$ [Hp Hperm HN Hosl] as %rs %err ⟨Hp, Hperm, HN, Hosl, %herr, %bn, #Herr, %hbn⟩
    · iframe; iframe #
      iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
      simp only [List.getD_cons_zero]
      iexact Hg
    ihave ⟨%ee, #Hee⟩ := os.errNotExist_of_pkgInit $$ Hos
    cases err with
    | nil => exact absurd rfl herr
    | ok ie =>
    try wp_auto
    wp_bind (App (App _ (Val #(GoInterface.ok ie))) (Val #ee))
    iunfold errIsNotExist at Herr
    iapply Herr $$ Hee
    inext
    wp_auto
    iapply HΦ
    iframe Hp Hperm Hu
    isplitl [HN Hsf Hc]
    · cases bn
      · ileft; isplitr; · ipureintro; rfl
        iunfold walAreaRes; iexists N, h, cl, Wn; iframe; ipureintro; exact ⟨a1, a2, a3, a4⟩
      · iright; isplitr; · ipureintro; rfl
        iunfold WalFs.walAreaResFree; iexists N, h, cl, Wn; iframe
        ipureintro; exact ⟨a1, a2, a3, a4, hNnm, hnone, hnW⟩
    iexists od; iframe HL
    isplitr
    · ipureintro; intro _; exact hod
    ipureintro; intro _ hne
    cases bn
    · exact absurd (hbn hne) (by decide)
    · rfl
  · obtain ⟨hJ, hX, b0, hb0w, hb0s⟩ := hp
    wp_apply wp_RDchild r nm _ [g] [go!".wal"] _ R jr _ (.only [nm]) _ hn J 1 (.except X) _ hj rfl hnmO
      (by simp [NameSet.Mem]) hJ
      $$ [Hsp Hn1 Hperm HJ Hosl] as %rs %err ⟨-, Hn1, Hperm, HJ, Hosl, Hout⟩
    · iframe; iframe #
      iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
      simp only [List.getD_cons_zero]
      iexact Hg
    iapply wp_notCrashed_acc _ _ rfl
    iintro Hnc
    imod walInv_existEnd C Mr R jr r (child r nm) J X hj nm q1 hn I hX
      $$ Hinv Hsi Hnc Hk Hl Htf Hn1 Ho HJ with ⟨Hnc, Hu⟩
    iframe Hnc
    imodintro
    icases Hout with (⟨%names, %rs', %hout, Hrs⟩ | ⟨%herr, #Herr⟩)
    · obtain ⟨rfl, -, hmem, -, hrd⟩ := hout
      have hb0 : b0 ∈ names := (hmem b0 (except_mem_of_walNameP hX hb0w)).1 hb0s
      have hne := readDirOut_wal_ne hrd hb0 hb0w
      try wp_auto
      ihave %hlen := ownSlice_len _ _ _ $$ Hrs
      have hl0 : rs.len ≠ W64 0 := by
        intro he
        rw [he] at hlen
        obtain ⟨h1, -⟩ := hlen
        have h0 : sint.nat (W64 0) = 0 := by rfl
        rw [h0] at h1
        exact hne (List.length_eq_zero_iff.1 h1)
      rw [decide_eq_false hl0]
      iapply HΦ
      iframe Hp Hperm Hu
      isplitl [HN Hsf Hc]
      · ileft; isplitr; · ipureintro; rfl
        iunfold walAreaRes; iexists N, h, cl, Wn; iframe; ipureintro; exact ⟨a1, a2, a3, a4⟩
      iexists od; iframe HL
      isplitr
      · ipureintro; intro hc; cases hc
      ipureintro; intro hn; exact absurd hn hc
    · ihave ⟨%ee, #Hee⟩ := os.errNotExist_of_pkgInit $$ Hos
      cases err with
      | nil => exact absurd rfl herr
      | ok ie =>
      try wp_auto
      wp_bind (App (App _ (Val #(GoInterface.ok ie))) (Val #ee))
      iunfold errIsNotExist at Herr
      iapply Herr $$ Hee
      inext
      wp_auto
      iapply HΦ
      iframe Hp Hperm Hu
      isplitl [HN Hsf Hc]
      · ileft; isplitr; · ipureintro; rfl
        iunfold walAreaRes; iexists N, h, cl, Wn; iframe; ipureintro; exact ⟨a1, a2, a3, a4⟩
      iexists od; iframe HL
      isplitr
      · ipureintro; intro hc; cases hc
      ipureintro; intro hn; exact absurd hn hc

/-- **`wal.Exist.spec`** (crash-aware since R4 item A, 2026-12-05): the core with the client's update given the start
step's `notCrashed`, committed unchanged (`walInvBody_existAU` at the commit `notCrashed ∗ Q o`), the token back. -/
theorem wal.Exist.wp_proof (C : WalCodec) (Mr : WalMarshal)
    (wp_WithExt : go_etcd_io.etcd.client.pkg.v3.fileutil.WithExt.spec (GF := GF) (hG := hG))
    (wp_RDabs : fileutil.ReadDir.specAbsentIs (GF := GF) (hG := hG))
    (wp_RDchild : fileutil.ReadDir.specChildIs (GF := GF) (hG := hG)) :
    wal.Exist.spec (GF := GF) C Mr := by
  intro R jr r dir nm qp Q ic hin hnmO
  iintro %Φ Hpre HΦ
  iapply (wal.Exist.wp_core C Mr wp_WithExt wp_RDabs wp_RDchild R jr r dir nm qp _
    (fun od => iprop(∃ o, Q o ∗ ⌜walOptLe o od⌝))
    (fun s => by
      iintro HA Hnc Hb
      ihave Hau := HA $$ Hnc
      imod walInvBody_existAU C Mr R jr r s dir
          (fun o => iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q o)) ic $$ Hau Hb
        with ⟨Hb, %o, ⟨Hnc, HQ⟩, %ho⟩
      imodintro
      iframe Hnc Hb
      iexists o
      iframe HQ
      ipureintro; exact ho) hin hnmO) $$ Hpre
  inext
  iintro %b ⟨Hp, Hres, Hperm, Hu, %od, ⟨%o, HQ, %ho⟩, %hb, %hn⟩
  iapply HΦ
  iframe
  isplitl [Hres]
  · icases Hres with (⟨-, Hres⟩ | ⟨-, Hres⟩)
    · iexact Hres
    · iapply walAreaResFree_res; iexact Hres
  isplitr
  · ipureintro
    intro hf
    exact existFalseOk_of_le ho (hb hf)
  ipureintro
  intro hon
  subst hon
  exact hn ((walOptLe_none_iff od).1 ho)

/-- **`Exist` from a free name** (#85 A6.1, 2026-12-10): with the name `nm` free in the program's part of the area
(`walAreaResFree`) and no failure of the file system on `dir`, `false`. The WAL is not at `nm` by name (the
pin's second arm gives a claim `.only [nm]` beside the area claim `N ∋ nm`: `osNames_disj`), so `ReadDir`'s `open`
meets no entry and, under `FsNoErrAt dir`, fails with `ENOENT`. -/
theorem wal.Exist.wp_coreFree (C : WalCodec) (Mr : WalMarshal)
    (wp_WithExt : go_etcd_io.etcd.client.pkg.v3.fileutil.WithExt.spec (GF := GF) (hG := hG))
    (wp_RDabs : fileutil.ReadDir.specAbsentIs (GF := GF) (hG := hG))
    (R : Roots) (jr : Ino) (r dir nm : GoString) (qp : Qp)
    (hin : InArea r dir nm) (hnmO : NameOk nm) (hF : FsNoErrAt dir) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        WalFs.walAreaOk C Mr R jr r ∗ osPathS R r (DFrac.own qp) jr ∗ WalFs.walAreaResFree jr nm ∗
        osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
    {{ (b : Bool), RET #b; osPathS R r (DFrac.own qp) jr ∗ ⌜b = false⌝ ∗ WalFs.walAreaResFree jr nm ∗
        osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok }} := by
  wp_start as ⟨#Hok, Hp, Hres, Hperm, Hu⟩
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, -, -, -, -, -, -, #Hfu, -, -, -, -, #Hos, -, -, #Hfp, #Hzp, -, -, -, -, -, -, -⟩
  try wp_auto
  wp_apply wp_WithExt as %g #Hg
  try wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  try wp_auto
  have hdc := dir_child hin
  subst hdc
  ihave #Hok' := Hok
  iunfold WalFs.walAreaOk at Hok'
  icases Hok' with ⟨#Hinv, #Hosi, #Hsi, %hrb0, %hrb1, -⟩
  iunfold WalFs.walAreaResFree at Hres
  icases Hres with ⟨%N, %h, %cl, %Wn, HN, Hsf, %a1, %a2, Hc, %a3, %a4, %hfree⟩
  obtain ⟨hNnm, hnmA, hnW⟩ := hfree
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  ihave Hemp : iprop(emp) $$ []
  · iemp_intro
  imod walInv_existStartNc C Mr R jr r (child r nm) nm N h Wn iprop(emp) (fun _ => iprop(emp))
    (fun s => by iintro - Hnc Hb; imodintro; iframe Hnc Hb) hin (a1 nm hin.1)
    $$ Hinv Hsi Hnc Hemp HN Hsf Hu with ⟨Hnc, HN, Hsf, %od, -, Hcase⟩
  icases Hcase with (⟨%hc, Hu⟩ | ⟨%hc, %J, %X, %hj, %q1, %q2, %hn, %I, %hp, Hn1, -⟩)
  rotate_left
  · -- the WAL by name: a claim `.only [nm]` beside `N ∋ nm`, impossible
    have hNne : N ≠ .only [nm] := by
      intro he
      have hm := a2 nm go!"a" hin.1
      rw [he] at hm
      simp only [NameSet.Mem, List.mem_singleton] at hm
      have := congrArg List.length hm
      simp at this
    imod osNames_disj R jr N (.only [nm]) _ _ h hn nm hNne hNnm (by simp [NameSet.Mem]) CoPset.subseteq_top
      $$ Hsi HN Hn1 with %hFal
    exact hFal.elim
  iframe Hnc
  imodintro
  obtain ⟨-, -, hnone, -⟩ := hc
  wp_apply wp_RDabs r nm _ [g] [go!".wal"] _ R jr _ 1 N _ h rfl hnmO hNnm hnone
    $$ [Hp Hperm HN Hosl] as %rs %err ⟨Hp, Hperm, HN, Hosl, %herr, %bn, #Herr, %hbn⟩
  · iframe; iframe #
    iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
    simp only [List.getD_cons_zero]
    iexact Hg
  ihave ⟨%ee, #Hee⟩ := os.errNotExist_of_pkgInit $$ Hos
  cases err with
  | nil => exact absurd rfl herr
  | ok ie =>
  try wp_auto
  wp_bind (App (App _ (Val #(GoInterface.ok ie))) (Val #ee))
  iunfold errIsNotExist at Herr
  iapply Herr $$ Hee
  inext
  wp_auto
  rw [hbn hF]
  iapply HΦ
  iframe Hp Hperm Hu
  isplitr
  · ipureintro; rfl
  iunfold WalFs.walAreaResFree; iexists N, h, cl, Wn; iframe
  ipureintro; exact ⟨a1, a2, a3, a4, hNnm, hnone, hnW⟩

/-- **`wal.Exist.specCreate`** (what `Create` uses): the core with no update (`free = false`), or from a free name
(`free = true`, `wp_coreFree`). -/
theorem wal.Exist.wp_specCreate (C : WalCodec) (Mr : WalMarshal)
    (wp_WithExt : go_etcd_io.etcd.client.pkg.v3.fileutil.WithExt.spec (GF := GF) (hG := hG))
    (wp_RDabs : fileutil.ReadDir.specAbsentIs (GF := GF) (hG := hG))
    (wp_RDchild : fileutil.ReadDir.specChildIs (GF := GF) (hG := hG)) :
    wal.Exist.specCreate (GF := GF) C Mr := by
  intro free R jr r dir nm qp hin hnmO hF
  cases free with
  | true =>
    iintro %Φ ⟨#Hpkg, #Hok, Hp, Hres, Hperm, Hu⟩ HΦ
    iapply (wal.Exist.wp_coreFree C Mr wp_WithExt wp_RDabs R jr r dir nm qp hin hnmO (hF rfl))
      $$ [Hp Hres Hperm Hu]
    · iframe; iframe #
      simp only [ite_true]
      iexact Hres
    inext
    iintro %b ⟨Hp, %hb, Hres, Hperm, Hu⟩
    iapply HΦ
    iframe Hp Hperm Hu
    iright
    iframe Hres
    ipureintro; exact hb
  | false =>
  iintro %Φ ⟨#Hpkg, #Hok, Hp, Hres, Hperm, Hu⟩ HΦ
  iapply (wal.Exist.wp_core C Mr wp_WithExt wp_RDabs wp_RDchild R jr r dir nm qp
    iprop(emp) (fun _ => iprop(emp))
    (fun s => by iintro - Hnc Hb; imodintro; iframe Hnc Hb) hin hnmO) $$ [Hp Hres Hperm Hu]
  · iframe; iframe #
    simp only [Bool.false_eq_true, ite_false]
    iexact Hres
  inext
  iintro %b ⟨Hp, Hres, Hperm, Hu, -⟩
  iapply HΦ
  iframe Hp Hperm Hu
  icases Hres with (⟨%hb, Hres⟩ | ⟨%hb, Hres⟩)
  · ileft; iframe Hres; ipureintro; exact ⟨hb, rfl⟩
  · iright; iframe Hres; ipureintro; exact hb

end proof

end EtcdGrove
end Perennial
