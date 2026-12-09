/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4-B; branch `robust-m4-data/2026-12-09`, not for landing).** The data component's restart:
the born store allocated at the next generation from the crash law's born output (`dataBoot_born`), the pieces of the
restart open the component can prove without the Go calls (`dataPin_setPk`: the commit invariant's pin set in the
handles' registry; `dataRunOpen_split`: `run false`'s closed file and payload lent to the open, `run true` rebuilt from
the open's keep; the recovery rename's abstract step, `dataRecoverAbs`, and its crash, `dataAbsCrash_ren`), and the
image fact at the end (`dataImageOk`, `imageOk_of_certs` keeping the payload). Defs tier: no Go call is proved here.

Findings for the lead (`robust/SCAFFOLD.md`, section "M4-B"):
- the crash law drops the client's payload `KBc` (`dataBk_crash`, `dataBody_crash_run`'s closed arm), so a restart's
  `run false` body and `imageOk_of_certs` need it from the caller: `dataBoot_born` takes it;
- `γdb` and `γk` cannot be fixed for the component's life: the crash carries neither half of `γdb` nor the shot `γk`,
  and a recovery rename moves `db` to a new inode; `dataBoot_born` re-allocates both (`DataN.regen`);
- `run false`'s file is `fileHoldsMDur`, which the crash-mode `Open` cannot take (`fileHoldsMDurC`); the crash leaves
  `dataBkLeft` (`S ∨ CI`), so `dataBoot_born` takes `D ≠ ∅` to refute the torn-`init` arm;
- `run false` holds no half of the `γpk` pin, so the open cannot set it: `dataBoot_born` hands that half to the caller;
- `DataPh` has no sub-state for a restart open in flight (the crash-mode open's record from its commit point to the
  commit invariant, `bkOpenRow`) nor for the recovery's stopped/renamed backend (`bkRenRow`); without them the
  restart open cannot be a component spec over `isDataStore`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.ImageOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

/-! ## The recovery's abstract step (pure) -/

section pure
variable [GooseExts]

/-- **The recovery rename's outcome** (`OpenSnapshotBackend`, `storage/backend.go:66-79`: `<j>.snap.db` renamed over
`db`): the backend is the received image `j`'s data, if `j` is a durable received image. The images are kept
(`snapOk` stays stable; the file `<j>.snap.db` is gone, which `snaps` does not track past the rename). -/
def dataRecoverAbs (d : DataAbs) (j : w64) : Option DataAbs :=
  (d.snaps !! j).map fun Ds => { d with db := some Ds, pend := none }

/-- **The rename in flight, as a pending commit**: before `syncDir` (`backend.go:75`) a crash keeps the old `db` or the
image's data, which is `DataAbs.pend`'s outcome set. -/
def dataRenPend (d : DataAbs) (Ds : backend.Data) : DataAbs := { d with pend := some Ds }

theorem dataAbsCrash_ren {d d' : DataAbs} {Ds : backend.Data} (hr : d.rest)
    (h : dataAbsCrash (dataRenPend d Ds) d') :
    d' = d ∨ d' = { d with db := some Ds, pend := none } := by
  unfold dataRenPend at h
  unfold DataAbs.rest at hr
  rcases h with rfl | ⟨D, hD, rfl⟩
  · left; cases d; simp_all
  · right; simp only [Option.some.injEq] at hD; subst hD; rfl

theorem dataRecoverAbs_some {d d' : DataAbs} {j : w64} (h : dataRecoverAbs d j = some d') :
    ∃ Ds, d.snaps !! j = some Ds ∧ d' = { d with db := some Ds, pend := none } := by
  unfold dataRecoverAbs at h
  rcases hs : d.snaps !! j with _ | Ds
  · rw [hs] at h; cases h
  · rw [hs] at h; simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨Ds, rfl, h.symm⟩

/-- The rename's sync settles it at the recovered state, which keeps the images and is at rest. -/
theorem dataRecoverAbs_rest {d d' : DataAbs} {j : w64} (h : dataRecoverAbs d j = some d') :
    d'.rest ∧ d'.snaps = d.snaps := by
  obtain ⟨Ds, -, rfl⟩ := dataRecoverAbs_some h
  exact ⟨rfl, rfl⟩

end pure

/-- **The component's names with a new payload pair `γdb` and backend file shot `γk`** (see the file header: neither
survives a crash in the component's carry). -/
def DataN.regen (c : DataN) (γdb γk : GName) : DataN := { c with γdb := γdb, γk := γk }

section regen
variable (c : DataN) (a b : GName)
theorem DataN.regen_R : (c.regen a b).R = c.R := rfl
theorem DataN.regen_dd : (c.regen a b).dd = c.dd := rfl
theorem DataN.regen_γd : (c.regen a b).γd = c.γd := rfl
theorem DataN.regen_γs : (c.regen a b).γs = c.γs := rfl
theorem DataN.regen_γf : (c.regen a b).γf = c.γf := rfl
theorem DataN.regen_γix : (c.regen a b).γix = c.γix := rfl
theorem DataN.regen_γk : (c.regen a b).γk = b := rfl
theorem DataN.regen_γdb : (c.regen a b).γdb = a := rfl
theorem dataImg_regen [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {GF : BundledGFunctors}
    [HeapGS HasLC.hasLC GF] (cl : DataCl GF) : dataImg (c.regen a b) cl = dataImg c cl := rfl
end regen

/-! ## The born store at a restart -/

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **`dataBoot_born`**: at the next generation `L`, from the crash law's born output at `d` (`dataIdle … true d`,
`dataCarry … true d`), the generation's shared invariant, the client's payload at the backend's data `D` and `D ≠ ∅`
(a born backend is an image, `bkPayload`'s `members` bucket; it refutes `dataBkLeft`'s torn-`init` arm), allocate the
data store of a new generation `g` at `run false` (the backend closed, at the regenerated names `c.regen γdb γk`), its
crash-side token `γt` (the caller's crash handler's), and code's halves of the open's and record's pins. Exported
beside it: `dataBorn`, the floor's lower bound at most `D`'s index, and the received images' saved indices. -/
theorem dataBoot_born (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (d : DataAbs) (D : backend.Data)
    (hdb : d.db = some D) (hD : D ≠ ∅) (E : CoPset) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
      iprop(dataIdle L c cl true d -∗ dataCarry L c cl true d -∗ osSharedInv (L := atCtxD L) c.R -∗ cl.KBc D D ={E}=∗
      ∃ (γdb γk γt : GName) (g : DataG),
        isDataStore (c.regen γdb γk) cl g γt ∗ token γt ∗
        dataPinNone (GName × Ino) g.γpk ∗ dataPinNone (Ino × backend.Data) g.γpr ∗
        dataBorn c.γf ∗ (∃ x : Nat, monoNatLbOwn c.γix x ∗ ⌜x ≤ cl.idx D⌝) ∗
        ([∗map] i ↦ _Ds ∈ d.snaps, snapSaved c.γd i))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hidle Hcarry #Hsi HKB
  iunfold dataIdle at Hidle
  icases Hidle with ⟨%hpend, Hidle⟩
  isimp only [↓reduceIte] at Hidle
  iunfold dataIdleBorn at Hidle
  icases Hidle with ⟨%jd, %J, %i0, %D', %hj, Hsp, Hdn, Hbk, Hkeep⟩
  obtain ⟨hjd, hD'⟩ := hj
  rw [hdb] at hD'
  cases hD'
  iunfold dataCarry at Hcarry
  isimp only [↓reduceIte] at Hcarry
  icases Hcarry with ⟨#Hborn, ⟨%x, Hx, %hx⟩, HsC⟩
  have hxD := hx D hdb
  ihave #Hxlb := monoNatLbOwn_get c.γix 1 x $$ Hx
  -- the closed file
  ihave Hf : iprop(bbolt.fileHoldsMDur i0 D) $$ [Hbk]
  · iunfold dataBkLeft at Hbk
    icases Hbk with (Hs | Hci)
    · iapply bbolt.fileHoldsMDurS_dur $$ Hs
    iunfold bbolt.fileHoldsMDurCI at Hci
    icases Hci with (Hc | ⟨%h0, -⟩)
    · iapply bbolt.fileHoldsMDurC_dur $$ Hc
    · iexfalso; ipureintro; exact hD h0
  -- the snapshot directory's invariant and token
  iunfold snapDirKeep at Hkeep
  icases Hkeep with ⟨%γk, %γl, %γh, #Hinv, Htk⟩
  -- the images' map
  ihave HS : iprop(∃ S : GMap w64 backend.Data, ghostMapAuth c.γs 1 S ∗
      ⌜∀ i D, d.snaps !! i = some D → S !! i = some D⌝ ∗ [∗map] i ↦ _D ∈ d.snaps, snapSaved c.γd i) $$ [HsC]
  · iunfold dataSnapsC at HsC
    icases HsC with (HS | ⟨%he, -, Hs⟩)
    · iexact HS
    · iexists (∅ : GMap w64 backend.Data)
      iframe Hs
      rw [he]
      isplitr
      · ipureintro; intro i D h; simp at h
      · iapply BigSepM.bigSepM_empty.2; iempintro
  icases HS with ⟨%S, HS, %hS, #Hsaved⟩
  -- fresh names
  imod ghostVar_alloc (GF := GF) (D, D) with ⟨%γdb, Hdb⟩
  icases ghostVar_split_half γdb (1 : Qp) (D, D) $$ Hdb with ⟨Hdb1, Hdb2⟩
  imod dghostVar_alloc (GF := GF) (some i0 : Option Ino) with ⟨%γk', Hk⟩
  imod dghostVar_persist γk' 1 (some i0 : Option Ino) $$ Hk with #Hk
  imod dghostVar_alloc (GF := GF) (some γk : Option GName) with ⟨%γps, Hps⟩
  imod dghostVar_persist γps 1 (some γk : Option GName) $$ Hps with #Hps
  imod dghostVar_alloc (GF := GF) (none : Option (Ino × backend.Data)) with ⟨%γpr, Hpr⟩
  icases dghostVar_split γpr (none : Option (Ino × backend.Data)) (DFrac.own (1 : Qp).half)
    (DFrac.own (1 : Qp).half) $$ [Hpr] with ⟨Hpr1, Hpr2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hpr
  imod dghostVar_alloc (GF := GF) (none : Option (GName × Ino)) with ⟨%γpk, Hpk⟩
  icases dghostVar_split γpk (none : Option (GName × Ino)) (DFrac.own (1 : Qp).half)
    (DFrac.own (1 : Qp).half) $$ [Hpk] with ⟨Hpk1, Hpk2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hpk
  imod token_alloc (GF := GF) with ⟨%γo, -⟩
  imod token_alloc (GF := GF) with ⟨%γt, Htt⟩
  let g : DataG := ⟨γps, γpr, γpk, γo⟩
  -- the handles' registry
  imod inv_alloc dataHN E (dataHB (c.regen γdb γk') cl g) $$ [Hpr1 Hpk1] with #Hreg
  · inext
    iunfold dataHB
    isplitr
    · iunfold pinSlot; iright; iexists γk
      isplitr
      · iunfold dataPin; iexact Hps
      iunfold snapHandle; iexists γl, γh
      simp only [DataN.regen_dd, DataN.regen_γd, dataImg_regen]; iexact Hinv
    isplitl [Hpr1]
    · iunfold pinSlot; ileft; iunfold dataPinNone; iexact Hpr1
    · iunfold pinSlot; ileft; iunfold dataPinNone; iexact Hpk1
  -- the store
  imod inv_alloc dataN E iprop(dataRep (c.regen γdb γk') cl g ∨ (crashed (hC := (atCtxD L).goose_crashGS) ∗ token γt))
    $$ [Hx Hsp Hdn Hf HKB Hdb1 Hdb2 Htk HS] with #Hst
  · inext
    ileft
    iunfold dataRep
    iexists d, (.run false)
    simp only [dataBodyAt, DataN.regen_dd, DataN.regen_R, DataN.regen_γf, DataN.regen_γix, DataN.regen_γk,
      DataN.regen_γdb]
    iexists jd, J, i0, D, D, x
    isplitr
    · ipureintro
      exact ⟨⟨hdb, .inl ⟨hpend, rfl⟩⟩, hjd, hxD, hxD⟩
    iframe Hborn Hx Hsp Hdn Hk
    isplitl [Hf HKB Hdb1]
    · simp only [dataBkRun, Bool.false_eq_true, ↓reduceIte]
      isplitr; · ipureintro; trivial
      iunfold dataBkClosed
      iframe Hf
      iunfold dataKB
      simp only [DataN.regen_γdb]
      iframe Hdb1 HKB
    isplitl [Hdb2]
    · iexact Hdb2
    simp only [dataSnapsB, ↓reduceIte, DataN.regen_γs, DataN.regen_γd]
    iexists γk
    isplitr; · iunfold dataPin; iexact Hps
    iframe Htk
    iexists S
    iframe HS Hsaved
    ipureintro; exact hS
  imodintro
  iexists γdb, γk', γt, g
  iframe Htt Hborn Hsaved
  isplitr
  · iunfold isDataStore
    isplitr; · iexact Hst
    iunfold dataH
    simp only [DataN.regen_R]
    isplitr; · iexact Hsi
    iexact Hreg
  isplitl [Hpk2]
  · iunfold dataPinNone; iexact Hpk2
  isplitl [Hpr2]
  · iunfold dataPinNone; iexact Hpr2
  iexists x
  iframe Hxlb
  ipureintro; exact hxD

end boot

/-! ## The restart open's component-side steps -/

section openStep
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The open's commit invariant pinned** (the restart open's last ghost step): code's half of `γpk`'s pin (from
`dataBoot_born`) and the commit invariant `bkHandle c cl x` the open made set the registry's slot at `x`; the pin is
what `run true`'s `dataBkOpen` holds. The registry is opened with a later credit, outside any `osAUnc` update. -/
theorem dataPin_setPk (c : DataN) (cl : DataCl GF) (g : DataG) (x : GName × Ino) :
    ⊢ £ 1 -∗ dataH c cl g -∗ dataPinNone (GName × Ino) g.γpk -∗ bkHandle c cl x ={⊤}=∗ dataPin g.γpk x := by
  iintro Hc #HH Hmine #Hbk
  iunfold dataH at HH
  icases HH with ⟨-, #Hreg⟩
  iinv Hreg with Hrb Hclose
  imod lc_fupd_elim_later $$ Hc Hrb with Hrb
  iunfold dataHB at Hrb
  icases Hrb with ⟨Hps, Hpr, Hpk⟩
  iunfold pinSlot at Hpk
  icases Hpk with (Hn | ⟨%y, #Hpy, -⟩)
  · iunfold dataPinNone at Hmine Hn
    imod dghostVar_update_halves (some x) g.γpk none none $$ Hmine Hn with ⟨H1, H2⟩
    imod dghostVar_persist g.γpk _ (some x) $$ H1 with #H1
    imod Hclose $$ [Hps Hpr] with -
    · inext
      iunfold dataHB
      iframe Hps Hpr
      iunfold pinSlot
      iright; iexists x
      iunfold dataPin
      iframe H1 Hbk
    imodintro
    iunfold dataPin
    iexact H1
  · iexfalso
    iunfold dataPin at Hpy
    iunfold dataPinNone at Hmine
    icases dghostVar_agree g.γpk _ _ _ _ $$ Hpy Hmine with %h
    cases h

/-- **`run false`'s closed backend, lent to the open**: the body at `run false` is the closed file with its payload
(`dataBkClosed`, the open's file input and the commit invariant's initial content) and a rest that, given the open's
keep (`dataBkOpen`: the commit invariant's pin, its token and a credit), is the body at `run true`, at the same abstract
state (the open changes no durable state). -/
theorem dataRunOpen_split (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) :
    dataBodyAt c cl g d (.run false) ⊢
      ∃ (i0 : Ino) (Dl : backend.Data), ⌜d.db = some Dl⌝ ∗ dataBkClosed c cl i0 Dl ∗
        (dataBkOpen g i0 -∗ dataBodyAt c cl g d (.run true)) := by
  simp only [dataBodyAt]
  iintro ⟨%jd, %J, %i0, %Dl, %Dc, %x, %htie, Hborn, Hx, Hsp, Hdn, Hbk, Hk, Hγ, Hsn⟩
  simp only [dataBkRun, Bool.false_eq_true, ↓reduceIte]
  icases Hbk with ⟨%he, Hcl⟩
  subst Dc
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := htie
  iexists i0, Dl
  isplitr; · ipureintro; exact h1
  iframe Hcl
  iintro Ho
  iexists jd, J, i0, Dl, Dl, x
  isplitr; · ipureintro; exact ⟨⟨h1, h2⟩, h3, h4, h5⟩
  iframe Hborn Hx Hsp Hdn Hk Hγ Hsn
  try simp only [dataBkRun, ↓reduceIte]
  iexact Ho

end openStep

/-! ## The image fact at restart -/

section image
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver bkImage

include package_sem in
/-- **`dataImageOk`** (`imageOk_of_certs` at the data component's payload, keeping it): the WAL's certificates from the
synced bound `n`, a crash prefix `Hs.take j` at or above `n` reading as `σ`, and the payload at the restart's backend
data `D` (`srvKB k D D`: the store's client payload, `DataCl.KBc := srvKB k`) give the image relation the newServer law
needs, and the payload back (for `dataBoot_born`'s `run false` body). -/
theorem dataImageOk (k : SrvKN GF) (dd : GoString) (cl : Cluster) (sl : Option GName) (Hs : WalHist)
    (n j : Nat) (σ : StorContents) (D : backend.Data) (hnj : n ≤ j) (hj : j ≤ Hs.length)
    (hrd : walRead (Hs.take j) = some σ) (hrf : walReadFacts σ) :
    ⊢ walHistCertsK cl sl k.νk.sd Hs n -∗ srvKB k D D -∗
      (∃ (i : w64) (A : List EntryModel) (m : Membership) (c : Nat), imageOk k dd σ i A D m c) ∗
        srvKB k D D := by
  iintro #Hc HKB
  ihave ⟨-, #Hsd⟩ := walHistCertsK_snapCert cl sl k.νk.sd Hs n j σ hnj hj hrd $$ Hc
  iunfold srvKB at HKB
  iunfold bkPayload at HKB
  icases HKB with ⟨⟨#Himg, -⟩, ⟨%c, Hauth, %hc⟩, ⟨%γf, %f, %hsd, Hfa, %hf⟩, ⟨#Hq1, #Hq2⟩, ⟨%pf, Hpa, %hpf⟩⟩
  iunfold bkImgAny at Himg
  icases Himg with ⟨%i, %A, %m, #Hi⟩
  ihave #Hi' := Hi
  iunfold bkImg at Hi'
  icases Hi' with ⟨#Hlb, %hp, #Hmv, #Hconf, #Hrow⟩
  have hidx : metaIdxOf D = i := metaIdxOf_encMeta (bkImage.bkImgRest_ci hp.2.1)
  have hc' := hc; rw [hidx] at hc'
  ihave Hrow2 : iprop(snapRowB2 k.γ dd σ i k.γd c ∗ monoNatAuthOwn γf 1 f) $$ [Hfa]
  · iunfold snapRowB2
    rcases hrf.2.2.2.2 with ⟨-, hb0⟩ | ⟨ms, hsn, hb⟩
    · iframe Hfa; ileft; ipureintro
      have : σ.b = 0 := by simp [StorContents.b, hb0]
      omega
    · have hbm : σ.b = uint.nat ms.Index' := by simp [StorContents.b, hb]
      iunfold walSnapDur at Hsd
      icases Hsd with (%hn | ⟨%m', %hm', #Hj⟩)
      · rw [hsn] at hn; cases hn
      rw [hsn] at hm'
      cases hm'
      rw [hsd]
      iunfold srvSnapSd at Hj
      icases Hj with (#Hsv | #Hlbf)
      · by_cases hbi : σ.b ≤ uint.nat i
        · iframe Hfa; ileft; ipureintro; omega
        · iframe Hfa; iright
          iexists ms.Index'
          isplitr; · ipureintro; omega
          isplitr; · iexact Hsv
          ileft; ipureintro; omega
      · -- the floor's bound `f`, read off a lower bound of the authority (kept)
        iunfold monoNatAuthOwn at Hfa
        iunfold monoNatLbOwn at Hlbf
        icombine Hfa Hlbf gives %Hv
        obtain ⟨-, hle⟩ := (MonoNat.both_dfrac_valid _ _ _).mp Hv
        have hle2 : uint.nat ms.Index' ≤ f := hle
        rw [hidx] at hf
        iunfold monoNatAuthOwn; iframe Hfa
        ileft; ipureintro; omega
  icases Hrow2 with ⟨Hrow2, Hfa⟩
  isplitl [Hrow2]
  · iexists i, A, m, c
    iunfold imageOk
    isplitr; · iexact Hi
    isplitr; · ipureintro; exact hidx
    iexact Hrow2
  iunfold srvKB
  iunfold bkPayload
  isplitr
  · isplitr
    · imodintro; iunfold bkImgAny; iexists i, A, m; iexact Hi
    · imodintro; iunfold bkImgAny; iexists i, A, m; iexact Hi
  isplitl [Hauth]; · iexists c; iframe Hauth; ipureintro; exact hc
  isplitl [Hfa]; · iexists γf, f; iframe Hfa; ipureintro; exact ⟨hsd, hf⟩
  isplitr; · isplitr; · iexact Hq1
             iexact Hq2
  iexists pf; iframe Hpa; ipureintro; exact hpf

end image

end Robust
end EtcdGrove
end Perennial
