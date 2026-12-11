/- Lean-first (no Rocq counterpart).

**Milestone 1, row D3: `bootstrapBackend(cfg, false)` at the store, from code's pieces** (etcd-grove-d4 hSC, sub-helper
D3b2, 2026-12-11). The low-level `bootstrapBackend.spec` (`Spec/.../etcdserver/bootstrapBackend.lean`) at its first-start
arm, in the crash mode `mfU g` (I-B: the staged payload `KBp`, D3-16), with the open's file input `Fx` code's half of the
claim on `member/snap/db` in `existHalf`'s form (I-F: `fileutil.Exist(cfg.BackendPath())`, `bootstrap.go:323` at the fork
`ffcd2bf6`), its update the store's (`dataOpenGlueU`: the client's `openStep` committed at the open, D3-11), and the
sync law that makes the created file's name durable (`syncBackendDir`, `bootstrap.go:332-340`;
`backend.nameAtFQJ_syncLaw`). The post assembles the opened store (`isDataStoreO`) and the open backend (`backendU … false`):
the record, its `Close` pieces, the rows with the path row `bPathQ` from the open's frame and the tag (I-F: the name is
the open's inode), and `Finalize`'s stage `(false, some (bOpenNames γB))` split ½ (code) / ¼ (`backendU`) / ¼ (the rows).

The pieces of code's side are taken explicitly (`dataBkFx_wp`), so that the handle's realization (`isDataStoreUS`, D3-14)
only has to produce them.

Defs tier: lemmas; the callee specs are hypotheses. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpenGlue
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpen
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendExistHalf

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (dataFPn dataBkPath dataView DataPh)

/-! ## The open's frames -/

section frames
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **Code's witness of the open's commit at the inode `i`** (I-B, I-F; `dataOpenWU` at some row state): the store at
`opened` on the backend file `i` of the snapshot directory `J` (`OpenBackend`, `bootstrap.go:326` at the fork
`ffcd2bf6`), and the client's `Q`. -/
def bkAU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (Q : DA → Unit → IProp GF)
    (J i : Ino) : IProp GF :=
  iprop(∃ x' : Ino × DirCl × DataSub × backend.Data, dataOpenWU c img g γd x' J i Q)

/-- **The open's update output** (`bootstrapBackend.spec`'s `Qc0`; I-F, `bootstrap.go:326`): the witness at the
outcome's inode. -/
def bkQuU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (Q : DA → Unit → IProp GF)
    (J : Ino) (y : Option (Nat × Nat × Ino) × Ino) : IProp GF :=
  bkAU c img g γd Q J y.2

/-- **The open's frame** (`Qo0`; I-F, `bootstrap.go:326`): the witness and code's share of the claim on the backend's
name, naming the outcome's inode. -/
def bkQoU (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (g : DataGU) (γd : GName) (Q : DA → Unit → IProp GF) (J : Ino) (y : Option (Nat × Nat × Ino) × Ino) : IProp GF :=
  iprop(bkAU c img g γd Q J y.2 ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 J))

/-- **The open's frame once the directory is synced** (`Qs0`; I-F, `syncBackendDir`, `bootstrap.go:332-340`): the
name durable (`nameAtFQJD`). -/
def bkQsU (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (g : DataGU) (γd : GName) (Q : DA → Unit → IProp GF) (J : Ino) (y : Option (Nat × Nat × Ino) × Ino) : IProp GF :=
  iprop(bkAU c img g γd Q J y.2 ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 J))

/-- The data the open finds (I-F, `bootstrap.go:323-326`): nothing at an absent name, the row's data at a file. -/
def bkD0U (hs : NamesH) (Dd : backend.Data) : backend.Data :=
  if hs.cur !! go!"db" = none then ∅ else Dd

theorem bkD0U_none {hs : NamesH} {Dd : backend.Data} (h : hs.cur !! go!"db" = none) : bkD0U hs Dd = ∅ := by
  unfold bkD0U; simp [h]

theorem bkD0U_file {hs : NamesH} {Dd : backend.Data} (h : ∃ i, hs.cur !! go!"db" = some (.file i)) :
    bkD0U hs Dd = Dd := by
  obtain ⟨i, hi⟩ := h
  unfold bkD0U; simp [hi]

/-- **The sync law** (`bootSyncLaw` at `mfU g`): the frame's claim gives the bound, and the commit past it the
durable name (`nameAtFQJ_syncLaw`). -/
theorem bkSyncLawU (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (Q : DA → Unit → IProp GF) (J : Ino)
    (hfs : ∃ cf, theFs GF = some cf) :
    ⊢ bootSyncLaw (mfU (GF := GF) g) (bkQoU cfg c img g γd Q J) (bkQsU cfg c img g γd Q J) := by
  obtain ⟨cf, hcf⟩ := hfs
  rcases cf with ⟨S, ok, has, ne⟩
  unfold bkQoU bkQsU
  simp only [bootSyncLaw, mfU, hcf, onFs_some hcf]
  letI := S; letI := ok; letI := has
  iintro %y ⟨HA, Hn⟩
  imod nameAtFQJ_syncLaw (GF := GF) _ _ _ _ $$ Hn with ⟨%n, Hlb, Hw⟩
  imodintro
  iexists n
  iframe Hlb
  iintro Hc
  iframe HA
  iapply Hw $$ Hc

end frames

/-! ## The file input -/

section input
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

theorem dataBkPath_child (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    dataBkPath cfg = child (config.snapDirOf cfg.DataDir') go!"db" := rfl

/-- **Code's half of the claim on `member/snap/db` in `existHalf`'s form** (I-F): the snapshot directory's path and a
share of its call permission, the claim's half (`db` no directory). -/
theorem existHalfPre_ofU [FsNoErrAll] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (R : Roots) (js : Ino)
    (q : Qp) (hs : NamesH) (hfit : DirFits cfg.DataDir') (hnd : ∀ J, hs.cur !! go!"db" ≠ some (.dir J)) :
    osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R (config.snapDirOf cfg.DataDir') DFrac.discard js ∗
      osCallPerm (callKey R (config.snapDirOf cfg.DataDir')) q ∗
      osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ⊢
    bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs := by
  unfold bootstrapBackend.existHalfPre
  rw [onFs_eq]
  iintro ⟨Hi, Hs, Hp, Hc, Hn⟩
  iexists R, config.snapDirOf cfg.DataDir', go!"db", DFrac.discard, q
  iframe Hi Hs Hp Hc Hn
  ipureintro
  exact ⟨rfl, by unfold NameOk; decide, by simp [NameSet.Mem], config.pathFits_backendPathOf hfit, hnd⟩

/-- `existHalf`'s claim as the crash-mode open takes it (`dataOpen0KC`'s input), with code's facts (`BtFOpenC.lean`'s
`existHalfPre_open`). -/
theorem existHalfPre_openU [FsNoErrAll] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (J : Ino) (h : NamesH)
    (Pn : NamesH → IProp GF) (hf : h.cur !! go!"db" = none ∨ ∃ i, h.cur !! go!"db" = some (.file i)) :
    bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) J (1 : Qp).half h ∗ □ Pn h ⊢
      onFs iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (qc : Qp),
        ⌜dataBkPath cfg = child d b ∧ NameOk b ∧
          (h.cur !! b = none ∨ ∃ i, h.cur !! b = some (.file i)) ∧ PathFits (dataBkPath cfg)⌝ ∗
        osInv ∗ osSharedInv R ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
        osNames J (.only [b]) (DFrac.own srvRowShare) h ∗ □ Pn h) := by
  unfold bootstrapBackend.existHalfPre
  rw [onFs_eq, onFs_eq]
  iintro ⟨⟨%R, %dr, %b, %dq, %qc, %hpp, Hi, Hs, Hp, Hc, Hn⟩, #HPn⟩
  obtain ⟨hpath, hb, -, hfit, -⟩ := hpp
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hpath.symm.trans (dataBkPath_child cfg))
    rwa [Fs.baseOf_child' _ _ hb, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  iexists R, dr, go!"db", dq, qc
  simp only [srvRowShare]
  iframe Hi Hs Hp Hc Hn HPn
  ipureintro; exact ⟨hpath, hb, hf, hfit⟩

/-- **The open's wand** (`bootstrapBackend.spec`'s `Fx -∗ ∀ P W Pk, newFileM …`): the store's update
(`dataOpenGlueU`) and code's claim in the open's form, through `dataOpen0KC` at the boot-stage mode. -/
theorem dataBkNewFileU [FsNoErrAll] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName) (x : Ino × DirCl × DataSub × backend.Data)
    (J0 i1 jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH) (D0 : backend.Data) (Pα : DA → Prop)
    (Q : DA → Unit → IProp GF)
    (hx : x.2.2.1 = some (jm, cm, some (js, hs))) (hcd : ∀ h, x.2.1 ≠ DirCl.whole h)
    (hfile : hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i))
    (hD0n : hs.cur !! go!"db" = none → D0 = ∅) (hD0f : (∃ i, hs.cur !! go!"db" = some (.file i)) → D0 = x.2.2.2)
    (hpre0 : bkPreImageU D0)
    (hfs : ∃ cf, theFs GF = some cf) (hnf : cfg.UnsafeNoFsync' = false) :
    dataOpenInU c img g γd x J0 i1 γk0 Pα Q ∗ dataStoreInvU c img g γd ∗ □ dataFPn js hs ⊢
      bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D0 (bkQuU c img g γd Q js) (bkQoU cfg c img g γd Q js)
          P W Pk (mfU g) := by
  iintro ⟨Hin, #Hs, #HPn⟩ Hpre
  ihave Hupd := dataOpenGlueU cfg c img g γd γk0 x js J0 i1 jm cm hs D0 Pα Q hx hcd hfile hD0n hD0f hpre0 hfs
    (bkQuU c img g γd Q js) (fun y x' => by unfold bkQuU bkAU; iintro H; iexists x'; iexact H) $$ Hin
  ihave Hn0 := existHalfPre_openU cfg js hs (dataFPn js) hfile $$ [Hpre]
  · iframe Hpre HPn
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨-, #HH, -, -⟩
  iunfold dataHU at HH
  icases HH with ⟨-, -, -, -, #Hgic, #Hgout, -⟩
  ihave #Hst := KBp_step (GF := GF) g.γpf
  ihave #Hsy := KBp_sync (GF := GF) g.γpf
  unfold mfU
  iapply dataOpen0KC cfg js hs D0 (KBp g.γpf) (fun Dl Dc => KBp_timeless g.γpf Dl Dc) (ICp g.γpf) (Outp g.γpf) g.γgic g.γgout g.γct
    (config.snapDirOf cfg.DataDir') hnf rfl (bkAU c img g γd Q js) (bkQuU c img g γd Q js) (bkQoU cfg c img g γd Q js)
    (fun _ => by unfold bkQuU; exact .rfl) (fun _ => by unfold bkQoU; exact .rfl) (dataFPn js)
  iframe Hn0 Hst Hsy Hgic Hgout Hupd

theorem dataMU_sub_topU : dataMU ⊆ (⊤ : CoPset) \ ↑Robust.dataN := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => dataN_disj_dataMU q ⟨hn, hq⟩⟩

/-- **The held backend is a pre-`Create` image, read at the entry** (I-F, D3-13/D3-15; `bootstrap.go:101`, no WAL): the
client's update, peeked at a `notCrashed` step and aborted, says every backend of the state (`db` or pending) is a
pre-image (`hPα`); the body at `first` (code's `γk` half refutes `opened`/`moved`, the view the spine arm, the pin
`bootstrapSnapshot`'s window, code's `γwin` half `removeBackendDurably`'s: the body's state is the abstract one) ties the
row's data `x.2.2.2` to it (`dataFirstTie`: `db`'s data, `∅` at none, or the pending one). Read only. -/
theorem dataBkPreEntryU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd γk0 : GName)
    (x : Ino × DirCl × DataSub × backend.Data) (J0 i1 : Ino) (Pα : DA → Prop) (Q : DA → Unit → IProp GF)
    (hPα : ∀ d, Pα d → ∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkImage.bkPreImage D0) :
    ⊢ dataStoreInvU c img g γd -∗ Robust.dataPin g.γps γk0 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      dataView g.toG (.first, J0, i1) -∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗ ghostVar g.γdr (1 : Qp).half x -∗
      ghostVar g.γwin ((1 : Qp).half) false -∗
      osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataView g.toG (.first, J0, i1) ∗
      dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ ghostVar g.γdr (1 : Qp).half x ∗
      ghostVar g.γwin ((1 : Qp).half) false ∗
      osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU ∗
      ⌜bkImage.bkPreImage x.2.2.2⌝ := by
  iintro #Hs #Hpin Hnc Hvw Hk Hdr Hwin0 Hau
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨#Hinv, -, -, -⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d, Hw, Hrest⟩
  iunfold dataRestU at Hrest
  icases Hrest with ⟨%hok, Hrm, %ph, Hb⟩
  rcases ph with _ | _ | _ | _ | _ | _ | _
  rotate_left
  · simp only [dataBodyU]
    icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, -, -, Hop, -⟩
    rcases ms with _ | ⟨jm', cm', _ | ⟨js', hs'⟩⟩
    · simp only [Robust.dataDbOpened]; iexfalso; iexact Hop
    · simp only [Robust.dataDbOpened]; iexfalso; iexact Hop
    · simp only [Robust.dataDbOpened]
      icases Hop with ⟨-, %γo, -, -, -, -, Hk', -⟩
      icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
      cases he
  · simp only [dataBodyU]
    icases Hb with ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J', %i0, %Dl, %Dc, -, -, -, -, -, Hk', -⟩
    icases dghostVar_agree g.γk _ _ _ _ $$ Hk Hk' with %he
    cases he
  all_goals try (simp only [dataBodyU]; iexfalso; iexact Hb)
  simp only [dataBodyU]
  icases Hb with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %a, %w, %htie, Hdirs, Hdbf, Hsn, Hau', Hwin⟩ | HL)
  rotate_left
  · iexfalso
    iunfold dataFirstLeftU at HL
    icases HL with ⟨%blank, %jd, %js, %hs, %a, %n, %hs0, -, -, -, -, -, -, -, ⟨%J, %i0, Hv⟩, -⟩
    icases Robust.dataView_agree g.toG _ _ $$ Hvw Hv with %hv
    simp at hv
  rcases w with _ | _
  rotate_left
  · iexfalso
    isimp only [dataSnapsWU, ↓reduceIte] at Hsn
    iapply dataPinQU_pinned g.γps γk0
    iframe Hpin Hsn
  -- `removeBackendDurably`'s window closed: the body's state is the abstract one
  iunfold dataWinU at Hwin
  icases Hwin with ⟨%wf, Hwb, %hwf⟩
  icases ghostVar_agree g.γwin _ _ _ _ $$ Hwin0 Hwb with %hwe
  subst hwe
  have haa := hwf rfl
  iunfold dataDirsFU at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, #Hcn, Hdr2, %hmt⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  -- the client's fact, peeked
  imod (fupd_mask_subseteq dataMU_sub_topU) with Hmc
  ihave Hacc := osAUncX_unfold _ _ _ dataMU $$ Hau
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%d0, ⟨Hα, %hpα⟩, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hw with %hd0
  subst hd0
  icases Hcl with ⟨Hab, -⟩
  imod Hab $$ [Hα] with Hau
  · try simp only
    isplitl [Hα]; · iexact Hα
    ipureintro; exact hpα
  imod Hmc with -
  have hpre : bkImage.bkPreImage Dd := by
    have hft := htie.2.1
    rw [haa] at hft
    rcases hft with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp only [DA.toAbs] at h1
      rcases hdb : d0.db with _ | D'
      · rw [hdb] at h1; simp only [Option.getD_none] at h1; subst h1; exact .inl rfl
      · rw [hdb] at h1; simp only [Option.getD_some] at h1; subst h1; exact hPα d0 hpα _ (.inl hdb)
    · exact hPα d0 hpα _ (.inr h2)
  imod Hclose $$ [Hw Hrm Hcd Hsr Hdr2 Hdbf Hsn Hau' Hwb] with -
  · inext; ileft
    iunfold dataRepU; iexists d0; iframe Hw
    iunfold dataRestU
    isplitr; · ipureintro; exact hok
    iframe Hrm
    iexists DataPh.first
    simp only [dataBodyU]
    ileft
    iexists blank, jd, cd, ms, n, Dd, a, false
    isplitr; · ipureintro; exact htie
    iframe Hdbf Hsn Hau'
    isplitl [Hcd Hsr Hdr2]
    · iunfold dataDirsFU
      iframe Hcd Hsr Hcn Hdr2
      ipureintro; exact ⟨hdirs, hmt⟩
    iunfold dataWinU; iexists false; iframe Hwb; ipureintro; exact hwf
  imodintro
  iframe Hnc Hvw Hk Hdr Hwin0 Hau
  ipureintro
  subst hxe
  exact hpre

/-- **Code's side at a made row, taken for the open** (`dataSnapBorrowU` without the give-back; I-F, `bootstrap.go:101`,
after `bootstrapSnapshot`, `:69`): the store opened once to read the root, the path's shape and the row's leftovers
(`dataLeftHA` at the crash keeping everything: the data and member directories name only their probe `.touch` and their
child); code's view, `γk` and row-state halves; the snapshot directory's path at discard with half of code's call
permission moved down the spine; code's half of the claim on `db` (coherent, `db` nothing or a file, its writes below
code's commit bound); code's share of the data and member directories with the spine (`dataHalfKA`, the other half of
the call permission); the snapshot directory's opened invariant and pin (`dataSnapInvCU`). -/
theorem dataBkTakeU [FsNoErrAll] (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (x : Ino × DirCl × DataSub × backend.Data) (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH)
    (hx : x.2.2.1 = some (jm, cm, some (js, hs))) :
    ⊢ dataStoreInvU c img g γd -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ dataCodeFxU c img g x ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ∃ (Jv iv : Ino) (qc : Qp) (nc : Nat),
        ⌜(∀ h, x.2.1 ≠ DirCl.whole h) ∧ HistCoh hs js (.only [go!"db"]) ∧
          (hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧ dbWritesBelow js hs nc⌝ ∗
        dataView g.toG (.first, Jv, iv) ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
        ghostVar g.γdr (1 : Qp).half x ∗
        osPathS g.R (config.snapDirOf c.dd) DFrac.discard js ∗ osCallPerm (callKey g.R (config.snapDirOf c.dd)) qc ∗
        osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗ osCommitLb nc ∗
        dataHalfKA c.dd ∗ dataSnapInvCU c img g x.2.2.1 := by
  iintro #Hs Hnc Hc
  obtain ⟨jx, cd, ms, Dd⟩ := x
  dsimp only at hx
  subst hx
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨-, #HH, -, -⟩
  iunfold dataHU at HH
  icases HH with ⟨#Hos, #Hab, #Hsi, -, -, -, -⟩
  iunfold dataCodeFxU at Hc
  icases Hc with ⟨%jd, %Jv, %iv, Hvw, Hp, Hcp, Hk, %hxx, Hnc0, Hdr, Hrc, Hdbc, -, -, #Hsic⟩
  obtain ⟨hjd, hmt⟩ := hxx
  dsimp only at hjd hmt
  subst jx
  ihave #Hpin := dataSnapInvCU_pinCU c img g _ $$ Hsic
  -- the root, the path's shape and the leftovers, read from the body
  imod dataFirstAccDU2 c img g γd ⊤ CoPset.subseteq_top Jv iv
    ((jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) : Ino × DirCl × DataSub × backend.Data)
    $$ Hs Hpin Hnc Hvw Hdr with ⟨Hnc, Hvw, Hdr, %blank, %n, %a, %hp, Hcdb, Hsr, #Hcn, Hdr2, Hdbf, Hsnaps, Hauth, Hback⟩
  have ⟨hgone, hL, hmt', hmk, hR, hcl, hlen⟩ := hp
  imod Hback $$ %cd %(some (jm, cm, some (js, hs))) %n %(And.intro hgone (And.intro hL (And.intro hmt' hmk)))
    Hcdb Hsr Hcn Hdr2 Hdbf Hsnaps Hauth with -
  icases (dataRowCU_made jd cd jm cm js hs Dd).1 $$ Hrc with ⟨%h1, %hd, %h2, %hm, %he, Hd, Hm, #Hsp⟩
  obtain ⟨hcd, hcm, htd, htm⟩ := he
  -- the claims' coherence
  ihave Hdbc := (dataDbClaimCU_some jm cm js hs).1 $$ Hdbc
  imod osNames_histCoh g.R jd _ _ hd CoPset.subseteq_top $$ Hsi Hd with ⟨Hd, %hcohd⟩
  imod osNames_histCoh g.R jm _ _ hm CoPset.subseteq_top $$ Hsi Hm with ⟨Hm, %hcohm⟩
  imod osNames_histCoh g.R js (.only [go!"db"]) _ hs CoPset.subseteq_top $$ Hsi Hdbc with ⟨Hdbc, %hcohs⟩
  have hA := hL (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
  have hmJ := (hmt jm cm (some (js, hs)) rfl).1
  have hmS := (hmt jm cm (some (js, hs)) rfl).2 js hs rfl
  obtain ⟨hA1, -, hA3⟩ := hA
  rcases hA3 with ⟨h3, -⟩ | ⟨jm', cm', ss, hms, hcdm, hB1, -, hB3⟩
  · rw [hmJ] at h3; cases h3
  simp only [Option.some.injEq, Prod.mk.injEq] at hms
  obtain ⟨rfl, rfl, rfl⟩ := hms
  have hdb : hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i) := by
    have hmem : (NameSet.only [go!"db"]).Mem go!"db" := by simp [NameSet.Mem]
    rw [← hcohs.2 (fun _ => True) (fun _ _ => trivial) go!"db" hmem]
    rcases hB3 with ⟨h6, -⟩ | ⟨js', hs', hss, -, h9⟩
    · rw [hmS] at h6; cases h6
    simp only [Option.some.injEq, Prod.mk.injEq] at hss
    obtain ⟨rfl, rfl⟩ := hss
    exact h9
  have hdN : ∀ b, (hd.cur !! b).isSome → b ∈ [go!".touch", go!"member"] := by
    intro b hb
    by_cases hbm : b = go!"member"
    · subst hbm; simp
    apply hA1 b
    have hmem : (NameSet.except [go!"member"]).Mem b := by simp [NameSet.Mem, hbm]
    subst hcd
    simp only [DirCl.val, hbm, ↓reduceIte]
    rw [hcohd.2 (fun _ => True) (fun _ _ => trivial) b hmem]
    exact hb
  have hmN : ∀ b, (hm.cur !! b).isSome → b ∈ [go!".touch", go!"snap"] := by
    intro b hb
    by_cases hbm : b = go!"snap"
    · subst hbm; simp
    apply hB1 b
    have hmem : (NameSet.except [go!"snap"]).Mem b := by simp [NameSet.Mem, hbm]
    subst hcm
    simp only [DirCl.val, hbm, ↓reduceIte]
    rw [hcohm.2 (fun _ => True) (fun _ _ => trivial) b hmem]
    exact hb
  -- the paths and the call permission: half down the spine, half for `dataHalfKA`
  have hcl' := bootSnap.cleanAbs_of_cleanAbsPath hcl
  icases spinePathsU g.R c.dd (DFrac.own 1) jd js hR $$ Hp Hsp with ⟨Hp, %jm', #HpM, #HpS⟩
  icases dataCallCU_take g c _ $$ Hcp with ⟨%q, Hcp, -⟩
  icases (Fs.osCallPerm_halves (callKey g.R c.dd) q).1 $$ Hcp with ⟨Hcp1, Hcp2⟩
  icases Fs.osCallPerm_child g.R c.dd go!"member" _ jd _ $$ Hp Hcp1 with ⟨Hp, Hcp1⟩
  icases Fs.osCallPerm_child g.R (child c.dd go!"member") go!"snap" _ jm' _ $$ HpM Hcp1 with ⟨-, Hcp1⟩
  icases Hnc0 with ⟨%nc, #Hlb, %hjs⟩
  imodintro
  iframe Hnc
  iexists Jv, iv, q.half, nc
  isplitr
  · ipureintro
    refine ⟨fun h0 e0 => (by rw [hcd] at e0; cases e0), hcohs, hdb, fun xe hxe hw => ?_⟩
    exact hjs jm cm js hs rfl xe hxe go!"db" (by decide) hw
  iframe Hvw Hk Hdr Hdbc Hlb Hsic
  rw [config.snapDirOf_cleanAbs hcl']
  iframe HpS Hcp1
  -- `dataHalfKA`
  unfold dataHalfKA
  rw [onFs_eq]
  iexists g.R, DFrac.own 1, q.half, jd, jm, js, hd, hm
  iframe Hos Hsi Hab Hp Hcp2 Hd Hm Hsp
  ipureintro
  exact ⟨by omega, htd, hdN, htm, hmN⟩

end input

/-! ## The post -/

section post
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- `newPostKM` at `bootLeft N` gives the open token apart, the leftover `bootLeftW N`. -/
theorem newPostKM_bootLeft_splitU (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (N : Nat) (b : Loc)
    (D : backend.Data) (t : Option Ino) :
    newPostKM γ P W Pk (bootLeft N) b D t ⊢ newPostKM γ P W Pk (bootLeftW N) b D t ∗ bOpen γ 1 := by
  unfold newPostKM
  iintro ⟨H1, H2, HK, Hr⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hw, Ho⟩
  iframe H1 H2 Hr Ho
  iunfold bootLeftW
  iexact Hw

/-- A crash-mode backend's stop channels hold its inode tag (`bootstrapBackend.lean`'s `isStopChansM_tagIno`). -/
theorem isStopChansM_tagInoU (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Option Ino) :
    isStopChansM (GF := GF) γ P W Pk b t ⊢ tagIno γ.db t := by
  unfold isStopChansM isStopChansAtM bModeTag
  iintro ⟨%sc, %dc, %γsc, %γdc, -, -, -, -, -, %gm, %gc, %gt, %gk, %gic, %gout, -, -, Ht⟩
  iexact Ht

/-- The tag's inode and code's share of the claim give the record's path row (`DataRestartOpen.lean`'s `dataBPathQ`). -/
theorem dataBPathQU (γd : DBNames) (path : GoString) (i0 J : Ino) :
    tagIno (GF := GF) γd (some i0) ∗ onFs (nameAtFQJ path srvRowShare i0 J) ⊢ bPathQ γd path srvRowShare J := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [tagIno, bPathQ, onFs_none hfs]
    iintro ⟨H, -⟩
    iexact H
  simp only [tagIno, bPathQ, onFs_some hfs]
  iintro ⟨#Ht, Hn⟩
  iexists i0
  iframe Ht Hn

theorem mfU_tagOf (g : DataGU) (i0 : Ino) : ((mfU (GF := GF) g).at i0).tagOf = some i0 := by
  simp [mfU, BModeF.at, BMode.tagOf]

/-- **The open frame's name, at either stage of the sync** (I-F): `nameAtFQJ` from `Qo0`, or from `Qs0` forgetting
the crash promise. -/
theorem bkQoS_split (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) (Q : DA → Unit → IProp GF) (J : Ino) (b : Bool)
    (y : Option (Nat × Nat × Ino) × Ino) :
    bootQoS b (bkQoU cfg c img g γd Q J) (bkQsU cfg c img g γd Q J) y ⊢
      bkAU c img g γd Q J y.2 ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 J) := by
  unfold bootQoS
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold bkQsU
    iintro ⟨HA, Hn⟩
    iframe HA
    rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
    · simp only [onFs_none hfs]; iexact Hn
    letI := S; letI := ok; letI := has
    simp only [onFs_some hfs]
    unfold nameAtFQJD nameAtFQJ
    icases Hn with ⟨%R, %d, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn, -⟩
    iexists R, d, b, dq, qc, h
    iframe Hp Hc Hn Hinv Hsh
    ipureintro; exact hp
  · simp only [↓reduceIte]
    unfold bkQoU
    iintro H; iexact H

/-- **The post's assembly** (see the file header): from `bootstrapBackend.spec`'s first-start success post at `mfU g`
(the row `Q := True`), the open's witness out of the path row's frame, and code's pieces the open did not take (the
stage whole, the removal counter's half, `dataHalfKA`, the snapshot directory's opened invariant): the opened store and
the open backend at stage `false`, and the client's `Q`. -/
theorem dataBkPostU (c : DataNU) (img : w64 → backend.Data → IProp GF) (p : BackendPU GF) (g : DataGU) (γd : GName)
    (hg : gnAt g γd) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) (Q : DA → Unit → IProp GF) (J : Ino) (bkl : Loc) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Ino)
    (hsn : bk.snapshot' = null) (hD : bootBackendData γA d D) :
    (bkl ↦ bk : IProp GF) ∗
      bootBackendRows cfg bk γA cil d p.cl (Lk := Lk)
        (Hp := storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
          (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB) ((fun _ _ => iprop(True)) γB)))
          cfg.UnsafeNoFsync' (bootQoS bk.beExist' (bkQoU cfg c img g γd Q J) (bkQsU cfg c img g γd Q J)) i0 (mfU g)) ∗
      bootBackendNewM p.cl p.N γA d D ((mfU (GF := GF) g).at i0).tagOf (Ir := Ir) (Q := fun _ _ => iprop(True)) ∗
      backend.wbTok d.γB ∗
      ghostVar g.γfin 1 ((false, none) : Bool × Option (GName × GName)) ∗ monoNatAuthOwn g.γrm (1 : Qp).half 0 ∗
      dataHalfKA cfg.DataDir' ∗ snapDirInvH (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) ⊢
    |={⊤}=> isDataStoreO c img γd ∗ backendU c img p γd bkl Lk Ir cfg false ∗ ∃ d, Q d () := by
  iintro ⟨Hbk, Hrows, Hnew, Hwb, Hfin, Hrm, Hhalf, #Hsi⟩
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ Hbk with #Hbk
  -- the open's witness and the name, out of the path row's frame
  iunfold bootBackendRows at Hrows
  icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, %hbe, H14, H15, Hpath, H17⟩
  isimp only [mfU_tagOf] at Hnew
  isimp only [storage.openOutM, mfU] at Hpath
  icases Hpath with ⟨Hci, ⟨%oc, Hq⟩, Hdir⟩
  icases bkQoS_split cfg c img g γd Q J _ _ $$ Hq with ⟨HA, Hn⟩
  iunfold bkAU at HA
  icases HA with ⟨%x', HA⟩
  iunfold dataOpenWU at HA
  icases HA with ⟨#Hs, Hvw, #Hk, -, -, HQ⟩
  -- the constructor's post: the tag, the claim key's half at 0, the open token apart
  iunfold bootBackendNewM at Hnew
  icases Hnew with ⟨Hnk, Hck⟩
  ihave Hck : dghostVar (GF := GF) γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) $$ [Hck]
  · rw [claimOfP_none (bootBackendData_claim0 hD)]; iexact Hck
  icases newPostKM_bootLeft_splitU _ _ _ _ _ _ _ _ $$ Hnk with ⟨Hnk, Hopen⟩
  ihave Hnk : iprop(newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be D (some i0) ∗
      tagIno d.γB.db (some i0)) $$ [Hnk]
  · iunfold newPostKM at Hnk
    icases Hnk with ⟨#HB, #HSC, Hnk⟩
    isplitl [Hnk]
    · iunfold newPostKM; iframe HB HSC Hnk
    · iapply isStopChansM_tagInoU $$ HSC
  icases Hnk with ⟨Hnk, #Htag⟩
  ihave #HB : iprop(isBackend d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB))) d.be ∗
      isStopChansM d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB))) d.be (some i0)) $$ [Hnk]
  · iunfold newPostKM at Hnk
    icases Hnk with ⟨#HB, #HSC, -⟩
    iframe HB HSC
  icases HB with ⟨#HB, #HSC⟩
  -- the record's path row
  ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i0 J $$ [Hn]
  · iframe Htag Hn
  -- `Finalize`'s stage: unset, at the open token's names, split ½ / ¼ / ¼
  imod ghostVar_update ((false, some (bOpenNames d.γB)) : Bool × Option (GName × GName)) g.γfin _ $$ Hfin with Hfin
  icases (ghostVar_split_half g.γfin 1 _).1 $$ Hfin with ⟨Hfc, Hfin⟩
  icases (ghostVar_split_half g.γfin (1 : Qp).half _).1 $$ Hfin with ⟨Hfin, Hfin2⟩
  imodintro
  isplitl [Hfc]
  · iunfold isDataStoreO
    iexists g
    iframe Hs
    isplitr; · ipureintro; exact hg
    iunfold dataCodePostU
    iexists i0, false, some (bOpenNames d.γB)
    iframe Hk Hfc Hsi
  isplitr [HQ]
  rotate_left
  · iexact HQ
  iunfold backendU
  iexists g, J, i0, d.γB, d.be
  iframe Hs Hvw Hk Hfin
  isplitr; · ipureintro; exact hg
  isplitl [Hopen]
  · iunfold bkCloseU
    iexists bk, d.P, mvcc.api.mvccW d.gx, batchLockInv γA (metaTMR p.cl γA.ph d.γB d.P (Ir d.γB)), d.be, some i0
    iframe Hbk HB HSC Hopen
    ipureintro; exact hbe.1
  isimp only [Bool.false_eq_true, ↓reduceIte]
  iunfold backendRowsU
  iexists bk, γA, cil, d, D, (fun _ => iprop(True)), (fun _ => iprop(True))
  iframe Hbk Hck Hrm Hhalf Hfin2
  isplitr; · ipureintro; exact ⟨rfl, rfl, hsn, hD⟩
  isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H17 Hci Hdir Hbp]
  · iunfold bootBackendRows
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H17
    isplitr; · ipureintro; exact hbe
    isplitl [Hci Hdir]
    · simp only [storage.openOutM, mfU]
      iframe Hci Hdir
      iexists oc
      simp only [bootQoS]
      split <;> itrivial
    · iexists J; iexact Hbp
  isimp only [Bool.false_eq_true, ↓reduceIte]
  rw [mfU_tagOf]
  iframe Hnk Hwb

end post

/-! ## The call, in the `dataDirs` arm -/

section call
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **`bootstrapBackend(cfg, false)` at a made row** (see the file header): code's side `dataCodeFxU x` at a row naming
`member/snap`, the stage whole, the commit invariant's token, the removal counter's half, the window flag's half, the
snapshot directory's pin, the open's certificate and the client's update (whose opening says every backend of the
state is a pre-image, `hPα`). The open's data `D0` is the row's (`bkD0U`): nothing at an absent name. -/
theorem dataBkFx_wp [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hspec : bootstrapBackend.spec (GF := GF) (hG := hG))
    (hEx : bootstrapBackend.existHalf.law (GF := GF) (hG := hG))
    (c : DataNU) (img : w64 → backend.Data → IProp GF) (p : BackendPU GF) (g : DataGU) (γd γk0 : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (hg : gnAt g γd)
    (hcfg : bootCfgOk cfg) (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (x : Ino × DirCl × DataSub × backend.Data) (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH)
    (hx : x.2.2.1 = some (jm, cm, some (js, hs))) (Pα : DA → Prop)
    (hPα : ∀ d, Pα d → ∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkImage.bkPreImage D0)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : DA → Unit → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos p.cl ∗ £ 3 ∗
        dataStoreInvU c img g γd ∗ dataCodeFxU c img g x ∗
        ghostVar g.γfin 1 ((false, none) : Bool × Option (GName × GName)) ∗ token g.γct ∗
        monoNatAuthOwn g.γrm (1 : Qp).half 0 ∗ ghostVar g.γwin ((1 : Qp).half) false ∗
        Robust.dataPin g.γps γk0 ∗ (□ ∀ lim : w64, openCertDefU p.cl lim g) ∗
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
          (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        (⌜err = GoInterface.nil⌝ ∗ isDataStoreO c img γd ∗ backendU c img p γd bkl Lk Ir cfg false ∗ ∃ d, Q d ()) ∨
        ⌜err ≠ GoInterface.nil⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hz, Hfg, Hvoff, #Htp, Hlc, #Hs, Hfx, Hfin, Hct, Hrm, Hwin, #Hpin, #Hcert, HLB, HIr, Hau⟩ HΦ
  ihave #Hs' := Hs
  iunfold dataStoreInvU at Hs'
  icases Hs' with ⟨-, #HH, -, %hfn⟩
  obtain ⟨-, hfit⟩ := hfn
  ihave #HH' := HH
  iunfold dataHU at HH'
  icases HH' with ⟨#Hos, -, #Hsi, -, -, -, %hfs⟩
  obtain ⟨cf, hcf⟩ := hfs
  haveI hneF : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  have hlen : cfg.DataDir'.length < 2 ^ 60 := by rw [← hdd]; have := hfit.1; omega
  have hnf : cfg.UnsafeNoFsync' = false := hcfg.2.2.2.2.2.2.1
  -- the entry: code's made row taken, the held backend's pre-image read off the client's update
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod dataBkTakeU c img g γd x jm cm js hs hx $$ Hs Hnc Hfx
    with ⟨Hnc, %Jv, %iv, %qc, %nc, %hpp, Hvw, Hk, Hdr, HpS, Hcp, Hdbc, #Hlb, Hhalf, Hsic⟩
  obtain ⟨hcd, hcoh, hfile, hbelow⟩ := hpp
  imod dataBkPreEntryU c img g γd γk0 x Jv iv Pα Q hPα $$ Hs Hpin Hnc Hvw Hk Hdr Hwin Hau
    with ⟨Hnc, Hvw, Hk, Hdr, Hwin, Hau, %hpre⟩
  imodintro
  iframe Hnc
  have hD0n : hs.cur !! go!"db" = none → bkD0U hs x.2.2.2 = ∅ := bkD0U_none
  have hD0f : (∃ i, hs.cur !! go!"db" = some (.file i)) → bkD0U hs x.2.2.2 = x.2.2.2 := bkD0U_file
  have hpre0 : bkImage.bkPreImage (bkD0U hs x.2.2.2) := by
    unfold bkD0U; split
    · exact .inl rfl
    · exact hpre
  have hnd : ∀ J, hs.cur !! go!"db" ≠ some (.dir J) := by
    intro J hJ
    rcases hfile with h | ⟨i, h⟩ <;> rw [h] at hJ <;> cases hJ
  -- `fileutil.Exist` on code's claim
  have hExT : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs ∗
        ⌜(b = false → bkD0U hs x.2.2.2 = ∅) ∧ (b = true → True)⌝ }} := by
    iintro %Φ' Hp HΦ'
    wp_apply (hEx (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs) $$ [Hp] as %b ⟨Hf, %hb⟩
    · iexact Hp
    iapply HΦ'
    iframe Hf
    ipureintro
    exact ⟨fun h => bkD0U_none (hb h _ _ (dataBkPath_child cfg) (by unfold NameOk; decide)), fun _ => trivial⟩
  have hS := hspec cfg false none p.N p.cl Lk Ir (fun _ _ => iprop(True))
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs) (mfU g)
    (bkD0U hs x.2.2.2) (bkQuU c img g γd Q js) (bkQoU cfg c img g γd Q js) (bkQsU cfg c img g γd Q js) True
    hlen hcfg hwb hdbo bootQMono_true (fun _ => hExT)
  simp only at hS
  -- the open's inputs
  isimp only [hdd] at HpS Hcp Hhalf
  ihave HFx := existHalfPre_ofU cfg g.R js qc hs (by rw [← hdd]; exact hfit) hnd $$ [HpS Hcp Hdbc]
  · iframe Hos Hsi HpS Hcp Hdbc
  ihave Hwand := dataBkNewFileU cfg c img g γd γk0 x Jv iv jm cm js hs (bkD0U hs x.2.2.2) Pα Q hx hcd hfile
    hD0n hD0f hpre0 ⟨cf, hcf⟩ hnf $$ [Hvw Hk Hdr Hwin Hct Hlc Hau]
  · isplitl [Hvw Hk Hdr Hwin Hct Hlc Hau]
    · iunfold dataOpenInU
      iframe Hs Hvw Hk Hdr Hwin Hct Hlc Hpin Hau
    iframe Hs
    iunfold dataFPn
    isplitr; · ipureintro; exact hcoh
    iexists nc
    iframe Hlb
    ipureintro; exact hbelow
  ihave #Hcert' := Hcert $$ %(storage.openLimit cfg)
  iunfold openCertDefU at Hcert'
  ihave #Hsy := bkSyncLawU cfg c img g γd Q js ⟨cf, hcf⟩
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg Hvoff HFx Hwand HLB HIr] as %bkl %err Hr
  · iframe Hfg Hvoff HLB HIr HFx Hwand
    try iframe #
    try (isplitr; · ipureintro; exact hpre0)
    try (iintro %_; itrivial)
  icases Hr with (%he | ⟨%he, %bk, %γA, %cil, %d, %D, %i0, Hbk, %hpp, Hrows, Hnew, Hwbt⟩)
  · iintro Hnc
    imodintro
    iframe Hnc
    iapply HΦ
    iright; ipureintro; first | exact he | exact he.1
  obtain ⟨hsn, hD, -⟩ := hpp
  iintro Hnc
  isimp only [dataSnapInvCU, hx, Robust.DataSub.snapMade, ↓reduceIte] at Hsic
  icases Hsic with ⟨#Hsdi, -⟩
  imod dataBkPostU c img p g γd hg cfg Lk Ir Q js bkl bk γA cil d D i0 hsn hD
    $$ [Hbk Hrows Hnew Hwbt Hfin Hrm Hhalf Hsdi] with ⟨HO, HU, HQ⟩
  · iframe Hbk Hrows Hnew Hwbt Hfin Hrm Hhalf Hsdi
  imodintro
  iframe Hnc
  iapply HΦ
  ileft
  iframe HO HU HQ
  ipureintro; exact he

/-- **`bootstrapBackend(cfg, false)` in the spine arm** (`dataCodeFSUT` at `dataFSTouchUS`: a crashed first start's
`member/snap`, `bootstrap.go:69` then `:101`), stated as the law the store-level triple takes until the spine arm's
open is proved (finding D3-17: `.opened` has no spine form). -/
abbrev dataBkFS.law [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (c : DataNU)
    (img : w64 → backend.Data → IProp GF) (p : BackendPU GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (Pα : DA → Prop) : Prop :=
  ∀ (g : DataGU) (γd γk0 : GName) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : DA → Unit → IProp GF),
  gnAt g γd →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos p.cl ∗ £ 3 ∗
      dataStoreInvU c img g γd ∗ dataCodeFSUT c img g (dataFSTouchUS c img g) ∗
      ghostVar g.γfin 1 ((false, none) : Bool × Option (GName × GName)) ∗ token g.γct ∗
      monoNatAuthOwn g.γrm (1 : Qp).half 0 ∗ ghostVar g.γwin ((1 : Qp).half) false ∗
      Robust.dataPin g.γps γk0 ∗ (□ ∀ lim : w64, openCertDefU p.cl lim g) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
      osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
        (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      (⌜err = GoInterface.nil⌝ ∗ isDataStoreO c img γd ∗ backendU c img p γd bkl Lk Ir cfg false ∗ ∃ d, Q d ()) ∨
      ⌜err ≠ GoInterface.nil⌝ }}

/-- **`bootstrapBackend(cfg, false)` at the store after `bootstrapSnapshot`** (`isDataStoreUS`; D3-14): the
`dataDirs` arm at a made row by `dataBkFx_wp`, the spine arm by `dataBkFS.law`. The shape of
`dataU.bootstrapBackend.spec` at `FDU` with the client's fact `Pα` in its update. -/
theorem dataBkUS_wp [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hspec : bootstrapBackend.spec (GF := GF) (hG := hG))
    (hEx : bootstrapBackend.existHalf.law (GF := GF) (hG := hG))
    (c : DataNU) (img : w64 → backend.Data → IProp GF) (p : BackendPU GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk) (Pα : DA → Prop)
    (hPα : ∀ d, Pα d → ∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkImage.bkPreImage D0)
    (hFS : dataBkFS.law c img p cfg Pα)
    (γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        ⌜bootCfgOk cfg⌝ ∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos p.cl ∗ £ 3 ∗ isDataStoreUS c img γd ∗ snapU c img γd ss ∗
        openCertU p.cl γd ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        osAUncX (L := hG.goose_localGS) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜Pα d⌝))
          (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMU }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        (⌜err = GoInterface.nil⌝ ∗ isDataStoreO c img γd ∗ snapU c img γd ss ∗
          backendU c img p γd bkl Lk Ir cfg false ∗ ∃ d, Q d ()) ∨
        ⌜err ≠ GoInterface.nil⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, Hvoff, #Htp, Hlc, HS, #Hsn, Hcert, HLB, HIr, Hau⟩ HΦ
  iunfold isDataStoreUS at HS
  icases HS with ⟨%g, %hg, #Hs, Hpre⟩
  ihave #Hsn' := Hsn
  iunfold snapU at Hsn'
  icases Hsn' with ⟨%g1, %hg1, -, -, %γk0, #Hpin, -⟩
  have h1 := gnAt_agree hg hg1
  subst h1
  iunfold openCertU at Hcert
  icases Hcert with ⟨%g2, %hg2, #Hc⟩
  have h2 := gnAt_agree hg hg2
  subst h2
  iunfold dataCodePreUS at Hpre
  icases Hpre with ⟨(⟨%x, %hmade, Hfx⟩ | Hfs), Hfin, Hct, Hrm, Hwin⟩
  · obtain ⟨jd, cd, ms, Dd⟩ := x
    rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
    · simp [Robust.DataSub.snapMade] at hmade
    · simp [Robust.DataSub.snapMade] at hmade
    wp_apply (dataBkFx_wp hspec hEx c img p g γd γk0 cfg hdd hg hcfg hwb hdbo (jd, cd, some (jm, cm, some (js, hs)), Dd)
        jm cm js hs rfl Pα hPα Lk Ir Q) $$ [Hfg Hvoff Hlc Hfx Hfin Hct Hrm Hwin HLB HIr Hau] as %bkl %err Hr
    · iframe Hfg Hvoff Hlc Hfx Hfin Hct Hrm Hwin HLB HIr Hau
      iframe #
    iapply HΦ
    icases Hr with (⟨%he, HO, HU, HQ⟩ | %he)
    · ileft; iframe HO HU HQ Hsn; ipureintro; exact he
    · iright; ipureintro; exact he
  · wp_apply (hFS g γd γk0 Lk Ir Q hg) $$ [Hfg Hvoff Hlc Hfs Hfin Hct Hrm Hwin HLB HIr Hau] as %bkl %err Hr
    · iframe Hfg Hvoff Hlc Hfs Hfin Hct Hrm Hwin HLB HIr Hau
      iframe #
    iapply HΦ
    icases Hr with (⟨%he, HO, HU, HQ⟩ | %he)
    · ileft; iframe HO HU HQ Hsn; ipureintro; exact he
    · iright; ipureintro; exact he

end call

/-! ## The facade (row D3) -/

section fam
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **`dataU.bootstrapBackend.spec` at the realization `FDU`** (row D3; `bootstrap.go:101`, `bootstrapBackend(cfg,
false)`, `:322-345`): `dataBkUS_wp` at the generation's context, the client's fact the skeleton's
(`bkPreImageU` of every backend of the state, D3-13/D3-15). Premises: the data directory is the configuration's, the
write-back budget and `dbOpensOk` (`bootstrapBackend.spec`'s), the low-level `bootstrapBackend.spec` and
`existHalf` law, the thread and receipt bounds (`OpenBackend`'s), and, until the spine arm's open is proved (D3-17),
`dataBkFS.law`. -/
theorem dataU.bootstrapBackend_holds [go.BasicIntoValInj]
    (c : DataNU) (imgF : GooseLocalGS GF → w64 → backend.Data → IProp GF) (p : BackendPU GF) (lim : w64)
    (L : GooseLocalGS GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hspec : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      EtcdGrove.bootstrapBackend.spec (GF := GF))
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalf.law (GF := GF))
    (hFS : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; haveI := hT; haveI := hR;
      dataBkFS.law c (imgF L) p cfg (fun d => ∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataU.bootstrapBackend.spec (FDU c imgF p lim L) cfg := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  haveI := hT
  haveI := hR
  intro γd ss Q Lk Ir
  simp only [FDU]
  exact dataBkUS_wp hspec hEx c (imgF L) p cfg hdd hwb hdbo _ (fun d h D0 hD => h D0 hD) hFS γd ss Q Lk Ir

end fam

end Skel
end etcd_dist
end EtcdGrove
end Perennial
