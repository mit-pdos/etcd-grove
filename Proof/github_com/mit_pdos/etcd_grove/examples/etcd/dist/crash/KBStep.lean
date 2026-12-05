/-
**R4 point 4: the backend payload's step law** (B4-R, 2026-12-05, `notes/etcd-crash-b4r-r4.md`, "Point 4"). The
crash-mode backend's commit invariant moves its payload `KB Dl Dn` at each commit by `kbStepI KB IC`
(`InvBackend.lean`), for every `Dl Dn`. For `srvKBW` (`CrashImageK.lean`) that law is not provable at any `IC` of
the committed data alone: the step must keep the counters' bounds `c ≤ metaIdxOf _ + 1`, `f ≤ metaIdxOf _`, which
`KB Dl Dn` relates to `Dl`/`Dn`, not to the new data `S`. (v2's `IC0 := ⌜S = D⌝` gives the identity only at
`Dn = D`.) The payload pinned at a floor `D0` does have one: `srvKBWF D0` bounds the counters by `D0`'s index and
asks of every data it names an index at least `D0`'s; its `IC` is `srvICF D0` (an image whose index is at least
`D0`'s). It implies `srvKBW` (`srvKBWF_srvKBW`). The old backend, the new one and `.kept`'s are its instances at
their opening data (`srvKBWF_open`). The certificate law (`kbIcLaw` at `srvICF`) is the open part (R1-c1).
Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageK
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK

open Iris Iris.BI Iris.ProofMode Fs backend bkImage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section kb
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

-- `srvKBWF` moved to `CrashImageK.lean` (R4 point 1: the slot's open row passes it).

/-- **The certificate at the floor `D0`**: the committed data is an image, at an index at least `D0`'s; (R2, decision
(4), etcd-grove-03 #50 7440349588) or the generation `γr` is retired (`srvRetired`, minted at the rename that unnamed
its file: the only commits that are not images, `applySnapshot`'s `oldbe.Close()` after the rename and its `syncDir`). -/
def srvICF (γ : SrvRaft) (ρo : ReqNames) (γr : GName) (D0 S : Data) : IProp GF :=
  iprop(srvRetired γr ∨ □ bkImgAny γ ρo S ∗ ⌜uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf S)⌝)

/-- An image at an index at least `D0`'s is a certificate (at any generation). -/
theorem srvICF_img (γ : SrvRaft) (ρo : ReqNames) (γr : GName) (D0 S : Data)
    (h : uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf S)) :
    □ bkImgAny (GF := GF) γ ρo S ⊢ □ srvICF γ ρo γr D0 S := by
  iintro #HI
  imodintro
  unfold srvICF
  iright
  iframe HI
  ipureintro; exact h

-- `srvKBWF_notRetired` (was `srvKBWF_srvKBW`), `srvKBWF_open`: in `CrashImageK.lean` with `srvKBWF`.

/-- **The step law of the floored payload** (`kbStepI` at `srvICF`): the new pair names `S` and one of the old two,
all images at an index at least `D0`'s, or the generation retired (by either side); the counters are untouched. -/
theorem srvKBWF_step (γ : SrvRaft) (ρo : ReqNames) (γm γf γr : GName) (D0 : Data) :
    ⊢ kbStepI (GF := GF) (srvKBWF γ ρo γm γf γr D0) (srvICF γ ρo γr D0) := by
  unfold kbStepI
  imodintro
  iintro %Dl %Dn %S HK #HI
  unfold srvKBWF srvICF bkPayload
  icases HK with ⟨HP, Hc, Hf⟩
  imodintro
  iframe Hc Hf
  icases HP with (#Hr | ⟨⟨#Hl, #Hn⟩, %hD⟩)
  · ileft; iexact Hr
  icases HI with (#Hr | ⟨#HS, %hS⟩)
  · ileft; iexact Hr
  iright
  by_cases hSn : S = Dn
  · simp only [hSn, ↓reduceIte]
    iframe Hl Hn
    ipureintro; exact hD
  · simp only [hSn, ↓reduceIte]
    iframe Hn HS
    ipureintro; exact ⟨hD.2, hS⟩

end kb

section renStepRow
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Classical in
/-- **The `.recover` rename's row step** (B4-R R4 step 4; R2, decision (4), etcd-grove-03 #50 7440349588): at the
rename's commit (the lent `renStep`'s update), from the stopped row's live tokens, pending snapshot name ((A)) and
credits, the old backend's file
and payload taken out of its commit invariant after `Close` (`cmtKc_take`: `dbFileDurC B.i0 Dn ∗ KB Dl Dn` at the
old generation `B.γr`), the snapshot backend's file `is` settled at `Ds` with the certificate of `Ds` (an image at an
index at least `B.Dn`'s: `metaIdxOf B.Dn = c < j = metaIdxOf Ds`) and `db`'s claim at the rows' share with the
old-or-new promise (`nameCrash_rename`): the renamed row, its payload moved to the snapshot backend's generation
`B.γr1` (`srvKBWF_regen`, while `srvLive B.γr` refutes the retired arm) and stepped by `Ds`'s certificate
(`srvKBWF_step`), the old generation retired (`srvLive_retire`: the witness `srvICF`'s left arm names), and the snapshot
name shot at `(is, Ds)` (`srvSnap_shoot`, (A), etcd-grove-03 #50 7441459898). -/
theorem srvBkRow_renameStep (γ : SrvRaft) (B : SrvRowsB GF) (KT : IProp GF) (j : w64) (is : Ino) (Ds Dl Dn : Data)
    (E : CoPset) :
    ⌜∃ c, theFs GF = some c⌝ ∗ srvLive B.γr ∗ srvLive B.γr1 ∗ srvSnapPending B.γs ∗ £ 1 ∗ £ 1 ∗
      onFs (bbolt.fileHoldsMDurC B.i0 Dn) ∗ srvKBWF γ B.ρo B.γm B.γf B.γr B.Dn Dl Dn ∗
      onFs (bbolt.fileHoldsMDurC is Ds) ∗ □ bkImgAny γ B.ρo Ds ∗
      ⌜uint.nat (metaIdxOf B.Dn) ≤ uint.nat (metaIdxOf Ds)⌝ ∗
      onFs (bkRenNameHQ B.J B.i0 is srvRowShare) ⊢
    |={E}=> srvBkRowT B KT (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn) (.renamed j) ∗ srvRetired B.γr ∗
      srvSnapShot B.γs is Ds := by
  iintro ⟨%hfs, Hv, Hv1, Hp, Hl1, Hl2, Hf0, HK, Hfs, #HI, %hI, Hn⟩
  ihave ⟨HK, Hv⟩ := srvKBWF_regen γ B.ρo B.γm B.γf B.γr B.γr1 B.Dn Dl Dn $$ [$HK $Hv]
  ihave #Hstep := srvKBWF_step (GF := GF) γ B.ρo B.γm B.γf B.γr1 B.Dn
  iunfold kbStepI at Hstep
  icases Hstep with #Hstep
  ihave #HIC := srvICF_img γ B.ρo B.γr1 B.Dn Ds hI $$ HI
  imod Hstep $$ %Dl %Dn %Ds HK HIC with HK
  imod srvLive_retire B.γr $$ Hv with #Hr
  imod srvSnap_shoot B.γs is Ds $$ Hp with #Hs
  imodintro
  iframe Hr Hs
  simp only [srvBkRowT]
  iframe Hv1
  isplitr
  · ipureintro; exact hfs
  isplitr [Hl1 Hl2]
  · iexists is, Ds, Dl, Dn
    iframe Hs Hf0 Hfs Hn HK
  · iapply (lc_split (n := 1) (m := 1)).2; iframe Hl1 Hl2

/-- **An image's settled file is the crash-mode open's settled file** (step 4, item 2): a settled file
(`fileHoldsMDurS`, what the snapshot directory keeps and `os.Rename` hands the lent update, (a)) of an image's data is
`fileHoldsMDurC`, the data being non-empty (`bkImgAny_not_fresh`, `fileHoldsMDurS_C`). -/
theorem bkImg_fileHoldsMDurS_C (γ : SrvRaft) (ρ : ReqNames) (i : Ino) (D : Data) :
    □ bkImgAny (GF := GF) γ ρ D ∗ onFs (bbolt.fileHoldsMDurS i D) ⊢ onFs (bbolt.fileHoldsMDurC i D) := by
  by_cases hD : D = ∅
  · iintro ⟨#HI, -⟩
    iexfalso
    iapply bkImgAny_not_fresh γ ρ D (Or.inl hD) $$ HI
  · rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
    · simp only [onFs_none hfs]
      iintro ⟨-, H⟩; iexact H
    · letI := S; letI := ok; letI := has
      simp only [onFs_some hfs]
      iintro ⟨-, H⟩
      iapply bbolt.fileHoldsMDurS_C i D hD $$ H

open Classical in
/-- **`srvBkRow_renameStep` from the settled file `os.Rename` hands the update** ((a), step 4, item 2): the snapshot
file as the snapshot directory keeps it (`fileHoldsMDurS`), upgraded by `bkImg_fileHoldsMDurS_C` with `Ds`'s image. -/
theorem srvBkRow_renameStepS (γ : SrvRaft) (B : SrvRowsB GF) (KT : IProp GF) (j : w64) (is : Ino) (Ds Dl Dn : Data)
    (E : CoPset) :
    ⌜∃ c, theFs GF = some c⌝ ∗ srvLive B.γr ∗ srvLive B.γr1 ∗ srvSnapPending B.γs ∗ £ 1 ∗ £ 1 ∗
      onFs (bbolt.fileHoldsMDurC B.i0 Dn) ∗ srvKBWF γ B.ρo B.γm B.γf B.γr B.Dn Dl Dn ∗
      onFs (bbolt.fileHoldsMDurS is Ds) ∗ □ bkImgAny γ B.ρo Ds ∗
      ⌜uint.nat (metaIdxOf B.Dn) ≤ uint.nat (metaIdxOf Ds)⌝ ∗
      onFs (bkRenNameHQ B.J B.i0 is srvRowShare) ⊢
    |={E}=> srvBkRowT B KT (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn) (.renamed j) ∗ srvRetired B.γr ∗
      srvSnapShot B.γs is Ds := by
  iintro ⟨%hfs, Hv, Hv1, Hp, Hl1, Hl2, Hf0, HK, Hfs, #HI, %hI, Hn⟩
  ihave Hfs := bkImg_fileHoldsMDurS_C γ B.ρo is Ds $$ [$HI $Hfs]
  iapply srvBkRow_renameStep γ B KT j is Ds Dl Dn E
  iframe Hv Hv1 Hp Hl1 Hl2 Hf0 HK Hfs HI Hn
  ipureintro; exact ⟨hfs, hI⟩

end renStepRow

/-! ### The lent rename (B4-R R4 step 4, item 2: the `.recover` rename's `renStep` instance over the slot's rows) -/

section renStepLent
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Classical in
/-- **The `.recover` rename's update, lent from the slot's rows** (B4-R R4 step 4, item 2; (J1), etcd-grove-03 #50
7442029890): the `renStep` code passes `OpenSnapshotBackend` at the rename of `<j>.snap.db` onto `dst = dsn/db`, with the
rows' share `½` of `db`'s claim (`s2 := some srvRowShare`) at the directory `B.J`. Its opening opens `srvFilesLent` at
`⟨w, .stopped⟩` (code's witness `Wt`), joins the row's `½` of `db`'s claim with code's lent half (`osNames_agree`, the
same directory by (J1), the name `db` by the names' validity), and takes the old backend's file and payload out of its
commit invariant (`cmtKc_take`, with code's `recClosed γo` and the row's `token B.γt`). An abort puts them back
(`cmtKc_untake`) and closes the rows at `.stopped`; so does a commit with no effect. A commit that renamed mints `db`'s
old-or-new promise (`nameCrash_rename`), steps the row (`srvBkRow_renameStepS`: the old generation retired, `γs` shot at
`(is, Ds)`) and closes the rows at `⟨w, .renamed j⟩`, leaving code the witness there and `srvSnapShot B.γs is Ds`. The
snapshot's certificate (`bkImgAny γ B.ρo Ds`) and index (`metaIdxOf B.Dn ≤ metaIdxOf Ds`, item 3) are code's. -/
theorem srvRenStepLent (Nk : Namespace) (hNk : (↑Nk : CoPset) ⊆ osAuMask)
    (hcmt : (↑cmtN : CoPset) ⊆ osAuMask \ ↑Nk)
    (Wt : RowPh → IProp GF) (γ : SrvRaft) (id : w64) (dd : GoString) (B : SrvRowsB GF) (KT KP : IProp GF)
    (w : WalPh) (j : w64) (γo : BNames) (P : BParams) (W Pk : IProp GF) (IC : Data → IProp GF) (gic : GName)
    (γd : DBNames) (src dst dsn : GoString) (Ds : Data) (hdst : dst = child dsn go!"db") :
    srvFilesLent Nk Wt (srvRowsT id B KT (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn))
        (srvRowsP dd B KP (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn)) ∗
      cmtInvKc γo P W Pk B.i0 (srvKBWF γ B.ρo B.γm B.γf B.γr B.Dn) IC gic B.γt ∗ recClosed γo ∗
      □ bkImgAny γ B.ρo Ds ∗ ⌜uint.nat (metaIdxOf B.Dn) ≤ uint.nat (metaIdxOf Ds)⌝ ∗
      Wt ⟨w, .stopped⟩ ⊢
    renStep src dst γd none (some srvRowShare) B.J (fun i => onFs (bbolt.fileHoldsMDurS i Ds))
      (fun is => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Ds)) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · iintro -
    unfold renStep
    ileft; ipureintro; exact hfs
  letI := S; letI := ok; letI := has
  have hfs' : ∃ c, theFs GF = some c := ⟨_, hfs⟩
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  unfold renStep
  simp only [onFs_some hfs, fracPlus]
  iintro ⟨#Hlent, #Hinv, #Hrc, #HI, %hI, HW⟩
  iunfold srvFilesLent at Hlent
  iright
  iintro %R %d %bs %bt %j0 %is %i0 %h %h' %l1 %l2 %hp #_ H1 H2 HF
  obtain ⟨-, hdst', -, hbt, -, -⟩ := hp
  have hbdb : bt = go!"db" := by
    have h1 := congrArg baseOf (hdst'.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hbt, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  iapply osAUnc_coiter _ _ _ iprop((osNames j0 (.only [bs]) (DFrac.own l1) h ∗
      osNames B.J (.only [go!"db"]) (DFrac.own l2) h') ∗ bbolt.fileHoldsMDurS is Ds ∗ Wt ⟨w, .stopped⟩)
    $$ [] [$H1 $H2 $HF $HW]
  iintro !> ⟨⟨H1, H2⟩, HF, HW⟩
  unfold osAUncPre
  iintro Hnc
  -- the rows at `.stopped`
  imod Hlent $$ %osAuMask %(⟨w, .stopped⟩ : RowPh) %hNk HW Hnc with ⟨Hnc, HT, #HP, Hcl⟩
  isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ] at HT
  icases HT with ⟨HWal, -, ⟨%h0, Hn0, #Hc0⟩, Hl1, Hl2, Htok, Hv, Hv1, Hpend⟩
  -- the old backend's file and payload taken (code's `recClosed`, the row's token)
  imod cmtKc_take γo P W Pk B.i0 (srvKBWF γ B.ρo B.γm B.γf B.γr B.Dn) IC gic B.γt (osAuMask \ ↑Nk)
      (fun _ _ => inferInstance) hcmt $$ [$Hinv $Hrc $Htok $Hnc] with ⟨Hnc, #Hst, %Dl, %Dn, Hfd, HK⟩
  -- the row's half of `db`'s claim joins code's lent one ((J1): the same directory)
  icases osNames_agree B.J (.only [go!"db"]) _ _ h0 h' $$ Hn0 H2 with %hh
  subst hh
  ihave H2 := (osNames_frac B.J (.only [go!"db"]) l2 srvRowShare h0).2 $$ [H2 Hn0]
  · iframe H2 Hn0
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ osAuMask \ ↑Nk from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [H1 H2]
  · iframe H1 H2
  iframe Hnc
  isplit
  · -- abort: the file and payload back, the rows closed at `.stopped`
    iintro ⟨H1, H2⟩
    imod Hmcl with -
    icases (osNames_frac B.J (.only [go!"db"]) l2 srvRowShare h0).1 $$ H2 with ⟨H2, Hn0⟩
    imod cmtKc_untake γo P W Pk B.i0 (srvKBWF γ B.ρo B.γm B.γf B.γr B.Dn) IC gic B.γt (osAuMask \ ↑Nk) Dl Dn
      hcmt hfs' $$ [$Hinv $Hst $Hrc $Hfd $HK] with Htok
    imod Hcl $$ %(⟨w, .stopped⟩ : RowPh) %(Std.IsPreorder.le_refl _) [HWal Hn0 Hl1 Hl2 Htok Hv Hv1 Hpend] [] with HW
    · isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ]
      iframe HWal Hl1 Hl2 Htok Hv Hv1 Hpend
      isplitr
      · ipureintro; exact hfs'
      iexists h0
      iframe Hn0 Hc0
    · iexact HP
    try dsimp only
    imodintro
    iframe HF HW
    iframe H1 H2
  · -- commit
    iintro %o Hβ
    imod Hmcl with -
    rcases o with _ | ⟨x, s⟩
    · -- no effect: as the abort
      isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hβ
      isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      icases Hβ with ⟨-, H1, H2⟩
      icases (osNames_frac B.J (.only [go!"db"]) l2 srvRowShare h0).1 $$ H2 with ⟨H2, Hn0⟩
      imod cmtKc_untake γo P W Pk B.i0 (srvKBWF γ B.ρo B.γm B.γf B.γr B.Dn) IC gic B.γt (osAuMask \ ↑Nk) Dl Dn
        hcmt hfs' $$ [$Hinv $Hst $Hrc $Hfd $HK] with Htok
      imod Hcl $$ %(⟨w, .stopped⟩ : RowPh) %(Std.IsPreorder.le_refl _) [HWal Hn0 Hl1 Hl2 Htok Hv Hv1 Hpend] []
        with -
      · isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ]
        iframe HWal Hl1 Hl2 Htok Hv Hv1 Hpend
        isplitr
        · ipureintro; exact hfs'
        iexists h0
        iframe Hn0 Hc0
      · iexact HP
      try dsimp only
      imodintro
      iframe H1 H2
      iintro %hs
      cases hs
    · -- renamed: `db`'s old-or-new promise, the row stepped, the rows closed at `.renamed j`
      isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hβ
      isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      icases Hβ with ⟨Hlog, H1, H2⟩
      icases (osNames_frac B.J (.only [go!"db"]) l2 srvRowShare _).1 $$ H2 with ⟨H2, Hn0⟩
      have hwd : (renFileEnt j0 bs B.J go!"db" is h0 s).op.Writes B.J go!"db" := by
        unfold renFileEnt
        exact Or.inl (by simp [Fs.MetaOp.slots])
      have hcd : (<[go!"db" := Fs.Node.file is]> h0.cur) !! go!"db" = some (Fs.Node.file is) :=
        GMap.lookup_insert _ _ _
      ihave #Hc1 := nameCrash_rename (hd := h0) (i0 := B.i0) (x := x) hwd hcd $$ Hc0
      ihave Hren : onFs (bkRenNameHQ B.J B.i0 is srvRowShare) $$ [Hn0]
      · simp only [onFs_some hfs, bkRenNameHQ]
        iexists _
        iframe Hn0 Hc1
      ihave HF : onFs (bbolt.fileHoldsMDurS is Ds) $$ [HF]
      · simp only [onFs_some hfs]; iexact HF
      iunfold dbFileDurC at Hfd
      imod srvBkRow_renameStepS γ B KT j is Ds Dl Dn (osAuMask \ ↑Nk) $$ [Hv Hv1 Hpend Hl1 Hl2 Hfd HK HF Hren]
        with ⟨Hrow, -, #Hs⟩
      · iframe Hv Hv1 Hpend Hl1 Hl2 Hfd HK HF Hren HI
        ipureintro; exact ⟨hfs', hI⟩
      have hle : (⟨w, .stopped⟩ : RowPh) ≤ ⟨w, .renamed j⟩ :=
        ⟨Std.IsPreorder.le_refl w, by simp [BkPh.rank], fun j1 j2 h1 _ => by simp [BkPh.idx] at h1⟩
      imod Hcl $$ %(⟨w, .renamed j⟩ : RowPh) %hle [HWal Hrow] [] with HW
      · isimp only [srvRowsT]
        iframe HWal Hrow
      · inext
        imodintro
        isimp only [srvRowsP, srvBkRowP] at HP
        isimp only [srvRowsP, srvBkRowP]
        icases HP with ⟨#HWP, #HSh, -⟩
        iframe HWP HSh
      try dsimp only
      imodintro
      iframe Hlog H1 H2
      iintro -
      iframe HW Hs

/-- **The floored payload read at the snapshot backend's opening data** (item 2): `srvKBWF … D0 X Ds` gives the
payload at `(Ds, Ds)` (`bkPayload X Ds` names `Ds`'s image, and its floor bound), and back (the persistent `X` side
kept). -/
theorem srvKBWF_top (γ : SrvRaft) (ρo : ReqNames) (γm γf γr : GName) (D0 X Ds : Data) :
    srvKBWF (GF := GF) γ ρo γm γf γr D0 X Ds ⊢
      srvKBWF γ ρo γm γf γr D0 Ds Ds ∗ (srvKBWF γ ρo γm γf γr D0 Ds Ds -∗ srvKBWF γ ρo γm γf γr D0 X Ds) := by
  unfold srvKBWF bkPayload
  iintro ⟨Hp, Hc, Hf⟩
  icases Hp with (#Hr | ⟨⟨#HX, #HD⟩, %hD⟩)
  · isplitl [Hc Hf]
    · iframe Hc Hf; ileft; iexact Hr
    · iintro ⟨-, Hc, Hf⟩; iframe Hc Hf; ileft; iexact Hr
  · isplitl [Hc Hf]
    · iframe Hc Hf
      iright
      isplitr
      · isplitl
        · iexact HD
        · iexact HD
      · ipureintro; exact ⟨hD.2, hD.2⟩
    · iintro ⟨-, Hc, Hf⟩
      iframe Hc Hf
      iright
      isplitr
      · isplitl
        · iexact HX
        · iexact HD
      · ipureintro; exact hD

open Classical in
/-- **The `.recover` case's `renamed → open1` update, lent from the slot's rows** (B4-R R4 step 4, item 2; (O2′),
ledger 2026-12-05): the crash-mode file input `newFileM` code passes `OpenBackend` for the snapshot backend, built from
`OpenSnapshotBackend`'s continuation (the renamed name at code's half, durable: `fileAtID`, with what the lent rename
left, code's witness at `⟨w, .renamed j⟩` and the shot `srvSnapShot B.γs is Ds`). Its opening opens `srvFilesLent` at
`⟨w, .renamed j⟩`, joins the row's `½` of `db`'s claim with code's (`osNames_agree`: the same history), and hands the
open the snapshot's settled file and the payload at `(Ds, Ds)` (`srvKBWF_top`); an abort closes the rows unchanged.
The commit closes them at `⟨w, .open1 j⟩` with the open's record (`bkRecAt`, persistent), code's crashed-side token
`token B.γt1`, and the row's half of the claim with code's durable promise (`durNamed is`, at the same history), and
leaves code the witness there. -/
theorem srvOpen1Lent (Nk : Namespace) (Wt : RowPh → IProp GF) (γ : SrvRaft) (id : w64) (dd : GoString)
    (B : SrvRowsB GF) (KT KP : IProp GF) (w : WalPh) (j : w64) (P : BParams) (W Pk : BNames → IProp GF)
    (IC : Data → IProp GF) (gic : GName) (dst dsn : GoString) (is : Ino) (Ds : Data)
    (hdst : dst = child dsn go!"db")
    (hNk : (↑Nk : CoPset) ⊆ (((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN) :
    srvFilesLent Nk Wt (srvRowsT id B KT (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn))
        (srvRowsP dd B KP (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn)) ∗
      srvSnapShot B.γs is Ds ∗ token B.γt1 ∗
      kbStepI (srvKBWF γ B.ρo B.γm B.γf B.γr1 B.Dn) IC ∗ savedPredOwn gic DFrac.discard IC ∗
      fileAtID dst srvRowShare is B.J (fun i => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs i Ds)) ⊢
    newFileM dst false Ds (Wt ⟨w, .open1 j⟩) P W Pk
      (.crash is (srvKBWF γ B.ρo B.γm B.γf B.γr1 B.Dn) IC gic B.γt1 rfl (fun _ _ => inferInstance)) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [fileAtID, onFs_none hfs]
    iintro ⟨-, -, -, -, -, Hf⟩
    iexfalso; iexact Hf
  letI := S; letI := ok; letI := has
  have hfs' : ∃ c, theFs GF = some c := ⟨_, hfs⟩
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  have hsplit : ∀ hh : NamesH, osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own 1) hh ⊣⊢
      osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own srvRowShare) hh ∗
        osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own srvRowShare) hh := by
    intro hh
    have hf := osNames_frac (L := hG.goose_localGS) B.J (.only [go!"db"]) srvRowShare srvRowShare hh
    unfold srvRowShare at hf ⊢
    rwa [Qp.half_add_half] at hf
  have hle : (⟨w, .renamed j⟩ : RowPh) ≤ ⟨w, .open1 j⟩ :=
    ⟨Std.IsPreorder.le_refl w, by simp [BkPh.rank], fun j1 j2 h1 h2 => Option.some.inj (h1.symm.trans h2)⟩
  simp only [newFileM, fileAtID, nameAtFQJD, onFs_some hfs]
  iintro ⟨#Hlent, #Hs, Htok, Hstep, Hsv, ⟨%R, %d, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn, #Hnc⟩, HW, -⟩
  obtain ⟨hpath, hb, hi, hfit⟩ := hp
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hpath.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hb, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  iunfold srvFilesLent at Hlent
  isplitr
  · ipureintro; trivial
  isplitr [Hstep Hsv]
  rotate_left
  · isplitl [Hstep]
    · iexact Hstep
    · iexact Hsv
  iexists B.J, go!"db", h
  isplitr
  · ipureintro; exact hi
  isplitl [Hp Hc]
  · iunfold nameDirF
    iexists R, d, dq, qc
    iframe Hinv Hsh Hp Hc
    ipureintro; exact ⟨hpath, hb, hfit⟩
  iapply osAUnc_coiter _ _ _ iprop(osNames B.J (.only [go!"db"]) (DFrac.own srvRowShare) h ∗
      Wt ⟨w, .renamed j⟩ ∗ token B.γt1) ((((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN)
    $$ [] [$Hn $HW $Htok]
  iintro !> ⟨Hn, HW, Htok⟩
  unfold osAUncPre
  iintro Hnc0
  -- the rows at `.renamed j`
  imod Hlent $$ %((((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN) %(⟨w, .renamed j⟩ : RowPh) %hNk HW Hnc0
    with ⟨Hnc0, HT, #HP, Hcl⟩
  isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkRenNameHQ] at HT
  icases HT with ⟨HWal, -, ⟨%is', %Ds', %Dl, %Dn, #Hs', Hf0, Hfs, ⟨%h0, Hn0, #Hc0⟩, HK⟩, Hl2, Hv1⟩
  icases srvSnapShot_agree B.γs is is' Ds Ds' $$ [$Hs $Hs'] with %hsa
  obtain ⟨hs1, hs2⟩ := hsa
  subst hs1; subst hs2
  -- the row's half of `db`'s claim joins code's: the same history
  icases osNames_agree B.J (.only [go!"db"]) _ _ h0 h $$ Hn0 Hn with %hh
  subst hh
  ihave Hn := (hsplit h0).2 $$ [Hn Hn0]
  · iframe Hn Hn0
  ihave ⟨HK, HKb⟩ := srvKBWF_top γ B.ρo B.γm B.γf B.γr1 B.Dn _ Ds $$ HK
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ ((((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN) \ ↑Nk
    from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn Hfs HK]
  · iframe Hn Hfs HK
  iframe Hnc0
  isplit
  · -- abort: the rows closed at `.renamed j`, unchanged
    iintro ⟨Hn, Hfs, HK⟩
    imod Hmcl with -
    ihave HK := HKb $$ HK
    icases (hsplit h0).1 $$ Hn with ⟨Hn, Hn0⟩
    imod Hcl $$ %(⟨w, .renamed j⟩ : RowPh) %(Std.IsPreorder.le_refl _) [HWal Hf0 Hfs Hn0 HK Hl2 Hv1] [] with HW
    · isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkRenNameHQ]
      iframe HWal Hl2 Hv1
      isplitr
      · ipureintro; exact hfs'
      iexists is, Ds, Dl, Dn
      iframe Hs Hf0 Hfs HK
      iexists h0
      iframe Hn0 Hc0
    · iexact HP
    try dsimp only
    imodintro
    iframe Hn HW Htok
  · -- commit: the rows closed at `.open1 j`
    iintro %u ⟨#Hrec, Hn⟩
    imod Hmcl with -
    icases (hsplit h0).1 $$ Hn with ⟨-, Hn0⟩
    icases (lc_split (n := 1) (m := 1)).1 $$ Hl2 with ⟨Hl1, Hl1'⟩
    imod Hcl $$ %(⟨w, .open1 j⟩ : RowPh) %hle [HWal Hn0 Hl1 Hl1' Htok Hv1] [] with HW
    · isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ]
      iframe HWal Hl1 Hl1' Htok Hv1
      isplitr
      · ipureintro; exact hfs'
      iexists is, Ds
      iframe Hs
      iexists h0
      iframe Hn0 Hnc
    · inext
      imodintro
      isimp only [srvRowsP, srvBkRowP, onFs_some hfs] at HP
      isimp only [srvRowsP, srvBkRowP, onFs_some hfs]
      icases HP with ⟨#HWP, #HSh⟩
      iframe HWP HSh
      iexists is, Ds, IC, gic, P, W, Pk
      iframe Hs Hrec
    try dsimp only
    imodintro
    iexact HW

/-- The floored payload's counters (item 3's abort: the settled row keeps them, `srvKBC`). -/
theorem srvKBWF_counters (γ : SrvRaft) (ρo : ReqNames) (γm γf γr : GName) (D0 Dl Dn : Data) :
    srvKBWF (GF := GF) γ ρo γm γf γr D0 Dl Dn ⊢ srvKBC γm γf D0 := by
  unfold srvKBWF srvKBC
  iintro ⟨-, Hc, Hf⟩
  iframe Hc Hf

open Classical in
/-- **The `.kept` case's `settled → open0` update, lent from the slot's rows** (B4-R R4 step 4, item 3; (T3a), ledger
2026-12-05): the crash-mode file input `newFileM` code passes `OpenBackend` for the kept backend file, from code's
half of `db`'s claim (`nameAtFQJ … srvRowShare B.i0 B.J`, held from the restart's start) and its witness at
`⟨w, .settled⟩`. Its opening opens `srvFilesLent` at `⟨w, .settled⟩`, joins the row's `½` with code's
(`osNames_agree`: the same history), and hands the open the settled file and the payload at `(B.Dn, B.Dn)` (the row's
counters `srvKBC` with its persistent images `bkPayload`, `srvKBW_split`, `srvKBWF_open`); an abort closes the rows
unchanged (the counters back, `srvKBWF_counters`). The commit closes them at `⟨w, .open0⟩` with the open's record
(`bkRecAt`, persistent), the row's credits, token and live tokens, and the row's half of the claim with its promise,
and leaves code the witness there. -/
theorem srvOpen0Lent (Nk : Namespace) (Wt : RowPh → IProp GF) (γ : SrvRaft) (id : w64) (dd : GoString)
    (B : SrvRowsB GF) (w : WalPh) (P : BParams) (W Pk : BNames → IProp GF)
    (IC : Data → IProp GF) (gic : GName) (dst dsn : GoString)
    (hdst : dst = child dsn go!"db")
    (hNk : (↑Nk : CoPset) ⊆ (((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN) :
    srvFilesLent Nk Wt (srvRowsT id B (srvKBC B.γm B.γf B.Dn) (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn))
        (srvRowsP dd B (bkPayload γ B.ρo B.Dn B.Dn) (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn)) ∗
      kbStepI (srvKBWF γ B.ρo B.γm B.γf B.γr B.Dn) IC ∗ savedPredOwn gic DFrac.discard IC ∗
      onFs (nameAtFQJ dst srvRowShare B.i0 B.J) ∗ Wt ⟨w, .settled⟩ ⊢
    newFileM dst false B.Dn (Wt ⟨w, .open0⟩) P W Pk
      (.crash B.i0 (srvKBWF γ B.ρo B.γm B.γf B.γr B.Dn) IC gic B.γt rfl (fun _ _ => inferInstance)) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro ⟨-, -, -, Hf, -⟩
    iexfalso; iexact Hf
  letI := S; letI := ok; letI := has
  have hfs' : ∃ c, theFs GF = some c := ⟨_, hfs⟩
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  have hsplit : ∀ hh : NamesH, osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own 1) hh ⊣⊢
      osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own srvRowShare) hh ∗
        osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own srvRowShare) hh := by
    intro hh
    have hf := osNames_frac (L := hG.goose_localGS) B.J (.only [go!"db"]) srvRowShare srvRowShare hh
    unfold srvRowShare at hf ⊢
    rwa [Qp.half_add_half] at hf
  have hle : (⟨w, .settled⟩ : RowPh) ≤ ⟨w, .open0⟩ :=
    ⟨Std.IsPreorder.le_refl w, by simp [BkPh.rank], fun j1 j2 h1 _ => by simp [BkPh.idx] at h1⟩
  simp only [newFileM, nameAtFQJ, onFs_some hfs]
  iintro ⟨#Hlent, Hstep, Hsv, ⟨%R, %d, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn⟩, HW⟩
  obtain ⟨hpath, hb, hi, hfit⟩ := hp
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hpath.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hb, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  iunfold srvFilesLent at Hlent
  isplitr
  · ipureintro; trivial
  isplitr [Hstep Hsv]
  rotate_left
  · isplitl [Hstep]
    · iexact Hstep
    · iexact Hsv
  iexists B.J, go!"db", h
  isplitr
  · ipureintro; exact hi
  isplitl [Hp Hc]
  · iunfold nameDirF
    iexists R, d, dq, qc
    iframe Hinv Hsh Hp Hc
    ipureintro; exact ⟨hpath, hb, hfit⟩
  iapply osAUnc_coiter _ _ _ iprop(osNames B.J (.only [go!"db"]) (DFrac.own srvRowShare) h ∗
      Wt ⟨w, .settled⟩) ((((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN)
    $$ [] [$Hn $HW]
  iintro !> ⟨Hn, HW⟩
  unfold osAUncPre
  iintro Hnc0
  -- the rows at `.settled`
  imod Hlent $$ %((((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN) %(⟨w, .settled⟩ : RowPh) %hNk HW Hnc0
    with ⟨Hnc0, HT, #HP, Hcl⟩
  isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ] at HT
  icases HT with ⟨HWal, -, Hf0, ⟨%h0, Hn0, #Hc0⟩, HKC, Hl1, Hl2, Htok, Hv, Hv1, Hpend⟩
  -- the row's half of `db`'s claim joins code's: the same history
  icases osNames_agree B.J (.only [go!"db"]) _ _ h0 h $$ Hn0 Hn with %hh
  subst hh
  ihave Hn := (hsplit h0).2 $$ [Hn Hn0]
  · iframe Hn Hn0
  -- the payload at `(B.Dn, B.Dn)`: the row's counters and its persistent images
  have hKPt : Timeless (bkPayload (GF := GF) γ B.ρo B.Dn B.Dn) := by unfold bkPayload; infer_instance
  ihave HKP : ▷ □ bkPayload γ B.ρo B.Dn B.Dn $$ []
  · isimp only [srvRowsP, srvBkRowP, onFs_some hfs] at HP
    icases HP with ⟨-, -, HKP⟩
    iexact HKP
  icases HKP with >#HKP
  ihave HK := (srvKBW_split γ B.ρo B.γm B.γf B.Dn).2 $$ [HKC]
  · iframe HKP HKC
  ihave HK := srvKBWF_open γ B.ρo B.γm B.γf B.γr B.Dn $$ HK
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ ((((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN) \ ↑Nk
    from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn Hf0 HK]
  · iframe Hn Hf0 HK
  iframe Hnc0
  isplit
  · -- abort: the rows closed at `.settled`, unchanged
    iintro ⟨Hn, Hf0, HK⟩
    imod Hmcl with -
    ihave HKC := srvKBWF_counters γ B.ρo B.γm B.γf B.γr B.Dn B.Dn B.Dn $$ HK
    icases (hsplit h0).1 $$ Hn with ⟨Hn, Hn0⟩
    imod Hcl $$ %(⟨w, .settled⟩ : RowPh) %(Std.IsPreorder.le_refl _)
      [HWal Hf0 Hn0 HKC Hl1 Hl2 Htok Hv Hv1 Hpend] [] with HW
    · isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ]
      iframe HWal Hf0 HKC Hl1 Hl2 Htok Hv Hv1 Hpend
      isplitr
      · ipureintro; exact hfs'
      iexists h0
      iframe Hn0 Hc0
    · iexact HP
    try dsimp only
    imodintro
    iframe Hn HW
  · -- commit: the rows closed at `.open0`
    iintro %u ⟨#Hrec, Hn⟩
    imod Hmcl with -
    icases (hsplit h0).1 $$ Hn with ⟨-, Hn0⟩
    imod Hcl $$ %(⟨w, .open0⟩ : RowPh) %hle [HWal Hn0 Hl1 Hl2 Htok Hv Hv1 Hpend] [] with HW
    · isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ]
      iframe HWal Hl1 Hl2 Htok Hv Hv1 Hpend
      isplitr
      · ipureintro; exact hfs'
      iexists h0
      iframe Hn0 Hc0
    · inext
      imodintro
      isimp only [srvRowsP, srvBkRowP, onFs_some hfs] at HP
      isimp only [srvRowsP, srvBkRowP, onFs_some hfs]
      icases HP with ⟨#HWP, #HSh, -⟩
      iframe HWP HSh
      iexists IC, gic, P, W, Pk
      iexact Hrec
    try dsimp only
    imodintro
    iexact HW

end renStepLent

end crashK
end EtcdGrove
end Perennial
