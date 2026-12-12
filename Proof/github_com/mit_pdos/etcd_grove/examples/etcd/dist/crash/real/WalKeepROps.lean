/- Lean-first (no Rocq counterpart).

**The restart store's steps** (raftcrash piece 4, step 2; ledger 2de0ebc413a item 2, amendment 2 and its follow-up
53778530443; I-W). Each Go call of the restart walk on the WAL is a step of the store `storeInvR` (`WalKeepR.lean`),
proved from the WAL package's plain specs (hypotheses here; the linking module passes their `wp_proof`s), with the
store opened inside the call's atomic update: m1's `WalUOps` pattern, no lens and no lent mode (crash-dev v2).

The code's side of the closed store is `walCodeRC`: the store's invariant and the area's persistent part, the area's
per-call rows, and the code's half of the pin at the WAL's incarnation, closed.

Defs tier: every callee spec is a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUOps
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Unsaved
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableNET
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TouchLend

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalKeepR

open Iris Iris.BI Iris.ProofMode Fs go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walNz walReadsOf walWrites)
open WalU (auxOf HandV)

/-! ## Pure facts of the closed files -/

/-- A raw history that wrote nothing is a server history that wrote nothing (the converse of the prototype's
`walNzH_of_srvHist`). -/
theorem walNz_srvHist_of [GooseExts] {H : List (WalOpG WalEnt)} (h : WalFs.walNzH H = []) :
    walNz (walSrvHist H) = [] := by
  unfold WalFs.walNzH at h
  unfold walNz walSrvHist
  rw [List.filter_eq_nil_iff] at h ⊢
  intro o ho
  obtain ⟨o1, ho1, rfl⟩ := List.mem_map.1 ho
  obtain ⟨o0, ho0, rfl⟩ := List.mem_map.1 ho1
  have := h _ ho0
  cases o0 <;> simp_all [walWrites, WalFs.walZeroB, hsEmptyP, WalOpG.toM, walOpMapE]

/-- **A saved WAL's files are not blank** (I-W): its durable state wrote a record, so `Exist`'s `false` arm
(`wal.ExistFalseOk`, a blank unnamed view) is refuted. -/
theorem walNzH_ne_of_saved [GooseExts] {d : WalDur} {Hs : WalHist} {c : StorContents} {H : List StorContents}
    (hs : walSrvHist d.H = Hs) (hr : c :: H = walReadsOf Hs) : WalFs.walNzH d.H ≠ [] := by
  intro h0
  have h1 := walNz_srvHist_of h0
  rw [hs] at h1
  have : walReadsOf Hs = [] := by
    unfold walReadsOf Robust.walReadsOfOps; rw [h1]; rfl
  rw [this] at hr; cases hr

/-- **A saved WAL whose snapshot records are above index 0 is not blank** (I-W; `unsaved.go:60-96`): a history that wrote
a record (`walNzH ≠ []`) has an operation that is not a `Save` of nothing; with `SnapPos` it is not a `SaveSnapshot` at
index 0 either, and a drop record is never blank, so `Unsaved`'s `true` arm (`walBlank`) is refuted. -/
theorem not_walBlank_of_nz [GooseExts] {H : List (WalOpG WalEnt)} (hnz : WalFs.walNzH H ≠ [])
    (hsp : SnapPos (walSrvHist H)) : ¬ WalFs.walBlank (H.map WalOpG.toM) := by
  intro hb
  apply hnz
  unfold WalFs.walNzH
  rw [List.filter_eq_nil_iff]
  intro o ho
  have hbo := hb _ (List.mem_map_of_mem ho)
  cases o with
  | save h es =>
    simp only [WalOpG.toM, WalFs.walOpBlank, List.map_eq_nil_iff] at hbo
    simp [WalFs.walZeroB, hbo.1, hbo.2]
  | snap m al =>
    simp only [WalOpG.toM, WalFs.walOpBlank] at hbo
    have hm : WalOpG.snap m al ∈ walSrvHist H := by
      unfold walSrvHist
      exact List.mem_map.2 ⟨WalOpG.snap m al, List.mem_map_of_mem ho, rfl⟩
    have := hsp m al hm
    rw [hbo] at this
    simp at this
  | drop h => simp only [WalOpG.toM, WalFs.walOpBlank] at hbo

/-! ## The code's closed handle and the read's update -/

section code
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The code's handle on the closed restart store** (I-W): the store's invariant and the area's persistent part,
the area's per-call rows, the code's half of the pin at the WAL's incarnation `i`, closed, and (ledger 2026-12-12,
piece 4 amendment 3) the client's half of the store's abstract state (`storeR_alloc`'s), which the open's
`RecordSnapshotDrop` moves with the store's half. No crash law reads it. And (piece 4 amendment 5) the store's record
of its history at rest, `histAtR` (`storeR_alloc`'s), which the open's per-call store steps read; and (amendment 6)
the store's record of its torn status at rest at this area and incarnation, `tornAtR` (`storeR_alloc`'s), which turns
a torn fact found earlier (`tornRR`) into `walTornI` here. -/
def walCodeRC (ℓ : WalU.WalLoc) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF) (i : Nat) : IProp GF :=
  iprop(∃ a : WalA GF, storeInvR a γw cl sd ∗ WalU.walAreaKeepU ℓ a ∗ walAreaFreshAK a ℓ.dir ∗
    ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗
    (∃ w : WalAbs, walAbsU (GF := GF) γw (1 : Qp).half w) ∗ (∃ Hs0 : WalHist, □ histAtR γw Hs0) ∗
    □ tornAtR γw a i)

/-- The store's namespace is in the WAL's update mask. -/
theorem walStoreRN_sub_walAuMask : (↑walStoreRN : CoPset) ⊆ WalFs.walAuMask := by
  have h1 : (↑walStoreRN : CoPset) ## ↑Fs.osN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑walStoreRN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
  have h3 : (↑walStoreRN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 p ⟨hp, hn⟩⟩, fun hn => h2 p ⟨hp, hn⟩⟩,
    fun hn => h3 p ⟨hp, hn⟩⟩

/-- **The closed files' view** (I-W): the durable state at the pinned incarnation, not blank, its snapshot records above
index 0 (`walFilesFactsC`'s `SnapPos`), and the files back from the same view. -/
theorem walRestRepAt_view (a : WalA GF) (i : Nat) (Hs0 : WalHist) (w : WalAbs) :
    walRestRepAt a i Hs0 w ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ d : WalDur, WalFs.walDirIsI a.dir i (some d) ∗ ⌜WalFs.walNzH d.H ≠ [] ∧ SnapPos (walSrvHist d.H)⌝ ∗
        (WalFs.walDirIsI a.dir i (some d) -∗ walRestRepAt a i Hs0 w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRepAt]; iintro H; iexfalso; iexact H
  · simp only [walRestRepAt]; iintro H; iexfalso; iexact H
  · simp only [walRestRepAt]
    iintro ⟨%σ, %id, %cid, Hf, %hr⟩
    iunfold walFilesK at Hf
    icases Hf with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
    iunfold WalFs.walDiskAtI at Hd
    iexists d
    iframe Hd
    isplitr
    · ipureintro
      exact ⟨walNzH_ne_of_saved hf.1.1 hr.2.2, by rw [hf.1.1]; exact hf.1.2.2.2.2.2.2.2.2⟩
    iintro Hd
    iexists σ, id, cid
    isplitl [Hd]
    · iunfold walFilesK
      iexists d
      iunfold WalFs.walDiskAtI
      iframe Hd Hn Hsy
      ipureintro; exact hf
    ipureintro; exact hr

/-- A restart history keeps a written record (`walRestartHist` only appends). -/
theorem walNz_restartHist_ne {Hs : WalHist} (h : walNz Hs ≠ []) : walNz (walRestartHist Hs) ≠ [] := by
  unfold walRestartHist
  split
  · rw [Robust.walNz_append]; intro h'; exact h (List.append_eq_nil_iff.1 h').1
  · exact h

/-- **The dropped files' view** (I-W; ledger piece 4 amendment 4): as the closed files' (`walRestRepAt_view`), at the
restart history: present, not blank, its snapshot records above index 0. -/
theorem walDropRepAt_view (a : WalA GF) (i : Nat) (Hs : WalHist) (w : WalAbs) :
    walDropRepAt a i Hs w ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ d : WalDur, WalFs.walDirIsI a.dir i (some d) ∗ ⌜WalFs.walNzH d.H ≠ [] ∧ SnapPos (walSrvHist d.H)⌝ ∗
        (WalFs.walDirIsI a.dir i (some d) -∗ walDropRepAt a i Hs w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hr
  iunfold walDropRepAt at Hr
  icases Hr with ⟨%σ, %id, %cid, %hw, Hf⟩
  iunfold walFilesK at Hf
  icases Hf with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  iunfold WalFs.walDiskAtI at Hd
  simp only [if_true] at hf
  iexists d
  iframe Hd
  isplitr
  · ipureintro
    refine ⟨fun h0 => walNz_restartHist_ne hw.2.1 ?_, by rw [hf.1.1]; exact hf.1.2.2.2.2.2.2.2.2⟩
    have h1 := walNz_srvHist_of h0
    rwa [hf.1.1] at h1
  iintro Hd
  iunfold walDropRepAt
  iexists σ, id, cid
  isplitr
  · ipureintro; exact hw
  iunfold walFilesK
  iexists d
  iunfold WalFs.walDiskAtI
  iframe Hd Hn Hsy
  ipureintro; simp only [if_true]; exact hf

/-- **A closed pin's view** (I-W): the store's representation at a pin whose tie is `none` is closed or dropped (the
open arm sets the tie), and either serves the read: the durable state at the pinned incarnation, saved, and the
representation back from the same view. -/
theorem walRepRS_view (a : WalA GF) (i : Nat) (Hs0 : WalHist) (w : WalAbs) :
    walRepRS a ((i, none) : PinR) Hs0 w ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(∃ d : WalDur, WalFs.walDirIsI a.dir i (some d) ∗ ⌜WalFs.walNzH d.H ≠ [] ∧ SnapPos (walSrvHist d.H)⌝ ∗
        (WalFs.walDirIsI a.dir i (some d) -∗ walRepRS a ((i, none) : PinR) Hs0 w))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hrep
  iunfold walRepRS at Hrep
  icases Hrep with (⟨%hp, Hrep⟩ | ⟨%h, %Hs0, %m0, %hh, -, -⟩ | ⟨%hp, Hrep⟩)
  · icases walRestRepAt_view a i Hs0 w $$ Hrep with ⟨%d, Hd, %hnz, Hback⟩
    iexists d
    iframe Hd
    isplitr
    · ipureintro; exact hnz
    iintro Hd
    iunfold walRepRS; ileft
    isplitr
    · ipureintro; exact hp
    iapply Hback $$ Hd
  · iexfalso; ipureintro; simp at hh
  · icases walDropRepAt_view a i Hs0 w $$ Hrep with ⟨%d, Hd, %hnz, Hback⟩
    iexists d
    iframe Hd
    isplitr
    · ipureintro; exact hnz
    iintro Hd
    iunfold walRepRS; iright; iright
    isplitr
    · ipureintro; exact hp
    iapply Hback $$ Hd

/-- What a closed read's update gives back: the pin's half, and the view a saved WAL's (present, not blank, its
snapshot records above index 0). -/
def viewQR (γw : GName) (i : Nat) (o : Option WalDur) : IProp GF :=
  iprop(ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗
    ⌜∃ d, o = some d ∧ WalFs.walNzH d.H ≠ [] ∧ SnapPos (walSrvHist d.H)⌝)

/-- **A read's update served by the closed store, its result weakened** (I-W; `storeR_viewAU` below with the
committed `viewQR` turned into any `P` it entails, e.g. the probe's pin's `⌜o ≠ none⌝ ∗ viewQR`, `walTouch_pin`). -/
theorem storeR_viewAUW (a : WalA GF) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)]
    (i : Nat) (P : Option WalDur → IProp GF) (hP : ∀ o, viewQR (GF := GF) γw i o ⊢ P o) :
    storeInvR a γw cl sd -∗ ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI a.dir i o }> @ WalFs.walAuMask, ∅
          <{ WalFs.walDirIsI a.dir i o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ P o }>)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hsi Hpin Hnc
  iauintro
  unfold atomic_acc
  iunfold storeInvR at Hsi
  imod inv_acc walStoreRN_sub_walAuMask $$ Hsi with ⟨Hi, Hclose⟩
  imod Hi with (Hb | Hl | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso
    iunfold storeLentR at Hl
    icases Hl with ⟨%h, %m, -, -, Hs, -⟩
    icases ghostVar_agree (auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
    simp at he
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold storeCoreR at Hb
  icases Hb with ⟨%w, %p, %Hs0, Hw, Hrep, #HhR, Hct, Hs, #Hcert⟩
  icases ghostVar_agree (auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
  subst he
  icases walRepRS_view a i Hs0 w $$ Hrep with ⟨%d, Hd, %hnz, Hback⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists (some d)
  iframe Hd
  isplit
  · iintro Hd
    imod Hmc with -
    ihave Hrep := Hback $$ Hd
    imod Hclose $$ [Hw Hrep Hct Hs] with -
    · inext; ileft
      iunfold storeCoreR
      iexists w, ((i, none) : PinR), Hs0
      iframe Hw Hct Hs Hcert Hrep HhR
    imodintro
    iframe Hnc Hpin
  · iintro Hd
    imod Hmc with -
    ihave Hrep := Hback $$ Hd
    imod Hclose $$ [Hw Hrep Hct Hs] with -
    · inext; ileft
      iunfold storeCoreR
      iexists w, ((i, none) : PinR), Hs0
      iframe Hw Hct Hs Hcert Hrep HhR
    imodintro
    iframe Hnc
    iapply hP
    iunfold viewQR
    iframe Hpin
    ipureintro; exact ⟨d, rfl, hnz⟩

/-- **A read's update served by the closed store** (I-W; the crash-aware shape of `wal.Exist.spec`'s and
`wal.Unsaved.spec`'s update): at the pinned incarnation `i`, the view is the closed (or dropped, `walRepRS_view`)
files', unchanged. The store's other arms are refuted: open and lent by the pin (its tie is set), crashed by
`notCrashed`. -/
theorem storeR_viewAU (a : WalA GF) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)]
    (i : Nat) :
    storeInvR a γw cl sd -∗ ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI a.dir i o }> @ WalFs.walAuMask, ∅
          <{ WalFs.walDirIsI a.dir i o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ viewQR γw i o }>)) :=
  storeR_viewAUW a γw cl sd i (viewQR γw i) (fun _ => .rfl)

/-- `viewQR`'s view is present. -/
theorem viewQR_some (γw : GName) (i : Nat) (o : Option WalDur) :
    viewQR (GF := GF) γw i o ⊢ iprop(⌜o ≠ none⌝ ∗ viewQR γw i o) := by
  iintro H
  iunfold viewQR at H
  icases H with ⟨Hpin, %ho⟩
  obtain ⟨d, rfl, hd⟩ := ho
  isplitr
  · ipureintro; simp
  iunfold viewQR
  iframe Hpin
  ipureintro; exact ⟨d, rfl, hd⟩

end code

/-! ## `Exist` -/

section exist
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`wal.Exist(cfg.WALDir())` at the closed restart store** (I-W; `bootstrap.go:75`, `wal/util.go` `Exist`;
`walR.Exist.spec`'s step): a read at the pinned incarnation. The WAL is saved, so its view is present and not blank,
and `Exist` answers `true` (its `false` arm needs a blank unnamed view, `wal.ExistFalseOk`). The code's handle back. -/
theorem walKeepR_exist
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (ℓ : WalU.WalLoc) (dir : GoString) (hdir : dir = ℓ.dir) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] (i : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ walCodeRC ℓ γw cl sd i }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
    {{ (b : Bool), RET #b; ⌜b = true⌝ ∗ walCodeRC ℓ γw cl sd i }} := by
  subst hdir
  iintro %Φ ⟨#Hpkg, Hc⟩ HΦ
  iunfold walCodeRC at Hc
  icases Hc with ⟨%a, #Hsi, #Hak, Haf, Hpin, Hwc, Hhr⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iunfold walAreaFreshAK at Haf
  icases Haf with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, hsp⟩ := hpa
  rw [← hdir]
  ihave Hau := storeR_viewAU a γw cl sd i $$ Hsi Hpin
  wp_apply (hEx a.R a.jr a.r a.dir go!"wal" (1 : Qp) (viewQR γw i) i hia WalU.nameOk_wal)
    $$ [Hpath Hres Hcp Htok Hau] as %b ⟨Hpath, Hres, Hcp, Htok, %o, HQ, %hb, -⟩
  · iframe; iframe #
  iunfold viewQR at HQ
  icases HQ with ⟨Hpin, %ho⟩
  obtain ⟨d, rfl, hnz, -⟩ := ho
  have hbt : b = true := by
    cases b with
    | true => rfl
    | false =>
      rcases hb rfl with h | ⟨d', h, hz, -⟩
      · cases h
      · cases h; exact absurd hz hnz
  subst hbt
  iapply HΦ
  isplitr
  · ipureintro; rfl
  iunfold walCodeRC
  iexists a
  iframe Hsi Hak Hpin Hwc Hhr
  iunfold walAreaFreshAK
  iframe Hpath Hres Hcp Htok Hao Hdd
  ipureintro; exact ⟨hdir, hia, hca, hsp⟩

/-- **`wal.Unsaved(cfg.Logger, cfg.WALDir())` at the closed restart store** (I-W; `bootstrap.go:89`, `unsaved.go`;
`walR.Unsaved.spec`'s step, `cl := false`): a read at the pinned incarnation. The WAL is saved and its snapshot records
are above index 0, so its history is not blank (`not_walBlank_of_nz`) and `Unsaved` does not answer `true` (its
`true` arm needs a blank history); its error, if any, is left to the caller. The code's handle back. -/
theorem walKeepR_unsaved
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (ℓ : WalU.WalLoc) (dir : GoString) (hdir : dir = ℓ.dir) (lg : Loc) (γw : GName) (cl : Cluster)
    (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (i : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walCodeRC ℓ γw cl sd i }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg)) (Val #dir))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err); ⌜b = false⌝ ∗ walCodeRC ℓ γw cl sd i }} := by
  subst hdir
  iintro %Φ ⟨#Hpkg, #Hz, Hc⟩ HΦ
  iunfold walCodeRC at Hc
  icases Hc with ⟨%a, #Hsi, #Hak, Haf, Hpin, Hwc, Hhr⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iunfold walAreaFreshAK at Haf
  icases Haf with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, hsp⟩ := hpa
  rw [← hdir]
  ihave Hau := storeR_viewAU a γw cl sd i $$ Hsi Hpin
  wp_apply (hUn lg a.R a.jr a.r a.dir go!"wal" (1 : Qp) (viewQR γw i) i false hia WalU.nameOk_wal hca a.fits)
    $$ [Hpath Hres Hcp Htok Hau] as %b %err ⟨Hpath, Hres, Hcp, Htok, %o, HQ, %hbt, -, -, -⟩
  · iframe; iframe #
    simp only [Bool.false_eq_true, ↓reduceIte]
    iempintro
  iunfold viewQR at HQ
  icases HQ with ⟨Hpin, %ho⟩
  obtain ⟨d, rfl, hnz, hsnap⟩ := ho
  have hbf : b = false := by
    cases b with
    | false => rfl
    | true =>
      obtain ⟨-, d', h, hbl⟩ := hbt rfl
      cases h
      exact absurd hbl (not_walBlank_of_nz hnz hsnap)
  subst hbf
  iapply HΦ
  isplitr
  · ipureintro; rfl
  iunfold walCodeRC
  iexists a
  iframe Hsi Hak Hpin Hwc Hhr
  iunfold walAreaFreshAK
  iframe Hpath Hres Hcp Htok Hao Hdd
  ipureintro; exact ⟨hdir, hia, hca, hsp⟩

end exist

/-! ## `IsDirWriteable` -/

section dirw
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`fileutil.IsDirWriteable(cfg.WALDir())` at the closed restart store** (I-W; `bootstrap.go:107`,
`client/pkg/fileutil/fileutil.go:36-45`; `walR.dirW.spec`'s step; ledger 2026-12-12 "dirW (D1)"): the probe of the WAL
directory, its `.touch` lent by the WAL invariant around the call (`WalFs.walTouch_pin`, at the pinned incarnation, the
store's view update `storeR_viewAUW`: a saved WAL is there). The area's file system does not fail (`walAreaKeepU`'s
`FsNoErr`), so the probe answers `nil` over whatever `.touch` holds (`IsDirWriteable.specNET`: a file a crash left
there is truncated, not an error). The code's handle back. -/
theorem walKeepR_dirW
    (hW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specNET (GF := GF) (hG := hG))
    (ℓ : WalU.WalLoc) (dir : GoString) (hdir : dir = ℓ.dir) (γw : GName) (cl : Cluster) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] (i : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ walCodeRC ℓ γw cl sd i }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #dir))
    {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ walCodeRC ℓ γw cl sd i }} := by
  subst hdir
  iintro %Φ ⟨#Hpkg, Hc⟩ HΦ
  iunfold walCodeRC at Hc
  icases Hc with ⟨%a, #Hsi, #Hak, Haf, Hpin, Hwc, Hhr⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  ihave #Hak' := Hak
  iunfold WalU.walAreaKeepU at Hak'
  icases Hak' with ⟨%hk, -⟩
  have hNE : Fs.FsNoErr := hk.2.1
  iunfold walAreaFreshAK at Haf
  icases Haf with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdir, hia, hca, hsp⟩ := hpa
  rw [← hdir]
  -- the call permission at the WAL directory (a child of the area's root)
  icases Fs.osPathS_callKey a.R a.r _ _ $$ Hpath with ⟨Hpath, %hk0⟩
  have hdc : a.dir = Fs.child a.r go!"wal" := by rw [hia.2]; simp [Fs.child]; rfl
  have hck : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by rw [hdc]; exact hk0 _
  ihave Hcd := Fs.osCallPerm_congr (1 : Qp) hck.symm $$ Hcp
  ihave Hau := storeR_viewAUW a γw cl sd i (fun o => iprop(⌜o ≠ none⌝ ∗ viewQR γw i o)) (viewQR_some γw i) $$ Hsi Hpin
  -- the pin (`WalFs.walTouch_pin`), at the call's first step; the release after it
  iapply wp_ncfupd_post _ _ rfl
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod WalFs.walTouch_pin walSrvMr a.R a.jr a.r a.dir go!"wal" i (viewQR γw i) hia
    $$ Hao Hres Htok Hau Hnc with ⟨Hnc, #Hos, #Hsi', %J, %X, %hJ, %q, %I, %hbX, Hp, Hq, HLd, #HL, Ht, Hrel⟩
  imodintro
  iframe Hnc
  wp_apply (hW a.dir a.R J (DFrac.own q) (.except X) WalFs.qQuarter ((1 : Qp).half + WalFs.qQuarter) (1 : Qp)
      hJ (WalFs.walTouchLd a.dir I J X) (by have := a.fits.1; omega) hbX WalFs.touch_quarter_three hNE
      (Fs.pathFits_of_dirFits a.fits (by decide)))
    $$ [Hp Hcd Hq HLd Ht] as ⟨Hp, Hcd, %hJ', Hq, HLd, %hJ'p⟩
  · iframe; iframe #
  iintro Hnc
  imod Hrel $$ %hJ' Hp Hq HLd [] Hnc with ⟨Hnc, Hres, Htok, %o, HQ⟩
  · rw [hJ'p.1]; simp only [WalFs.tmpEnt]; iempintro
  imodintro
  iframe Hnc
  iunfold viewQR at HQ
  icases HQ with ⟨Hpin, -⟩
  ihave Hcp := Fs.osCallPerm_congr (1 : Qp) hck $$ Hcd
  iapply HΦ
  isplitr
  · ipureintro; rfl
  iunfold walCodeRC
  iexists a
  iframe Hsi Hak Hpin Hwc Hhr
  iunfold walAreaFreshAK
  iframe Hpath Hres Hcp Htok Hao Hdd
  ipureintro; exact ⟨hdir, hia, hca, hsp⟩

end dirw

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
